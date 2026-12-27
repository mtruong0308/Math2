# Forward variable-order quantization \(U_\alpha=D_x\mathcal W_{1-\alpha(\cdot)}\) on exponential modes: exact first-order defect and sign reversal of the group-law obstruction

**Member:** `m3`, swarm `smy594pev`  
**Direction:** `d5` (variable-order fractional calculus; alternative quantizations and composition laws, left open by `smy58ipnt/m8`)  
**Status:** self-contained theorem/counterexample package. RH is neither assumed nor proved. No literature-priority claim is made.

---

## 0. Scope and summary

The accepted report `smy58ipnt/m8` constructed the **frozen-order** variable-order quantization
\[
(V_\alpha F)(x)=\frac1{\Gamma(1-\alpha(x))}\int_0^\infty
w^{-\alpha(x)}F'(x-w)\,dw
=\mathcal W_{1-\alpha(\cdot)}D_xF
\]
on the theta-kernel remainder class \(\mathfrak A\), for smooth order functions \(0<\alpha(x)<1\). It proved that the constant-order group law \(\mathscr D_\alpha\mathscr D_\beta=\mathscr D_{\alpha+\beta}\) fails for \(V_\alpha\), with a positive first-order defect at \(x=0\) for a cosine order \(\alpha_\varepsilon=a+\varepsilon\cos(kx)\). Its Section 6 item 1 explicitly left unclassified the **alternative placement**
\[
U_\alpha:=D_x\mathcal W_{1-\alpha(\cdot)}
\]
(derivative outside the variable-order Riemann–Liouville/Weyl integral), and displayed only its action on a mode.

This report settles the composition/group-law behavior of \(U_\alpha\) in a narrow, complete form:

1. \(U_\alpha\) is well defined on \(\mathfrak A\), maps \(\mathfrak A\) into itself for smooth \(0<\alpha<1\) with bounded derivatives, and reduces to the archived constant-order operator \(\mathscr D_c=D_x\mathcal W_{1-c}\) when \(\alpha\equiv c\). Moreover
   \[
   U_\alpha F=V_\alpha F+\alpha'(x)N_\alpha F,
   \]
   with an explicit order-derivative integral operator \(N_\alpha\) (Lemma 1.2).
2. On exponential modes \(e^{\lambda x}\) (\(\Re\lambda>0\)),
   \[
   U_\alpha e^{\lambda x}(x)
   =e^{\lambda x}\lambda^{\alpha(x)}
     \left(1+\frac{\alpha'(x)\log\lambda}{\lambda}\right).
   \tag{0.1}
   \]
   For real \(\lambda=Z>0\) this is the formula displayed in `smy58ipnt/m8`, Section 6 item 1; the complex-\(\lambda\) version is used below for products \(h(x)e^{Zx}\) with \(h=\cos(kx)\).
3. **Main theorem** (Theorem 2.3). For \(a\in(0,\tfrac12)\), \(k\ne0\), \(Z>1\) and
   \[
   \alpha_\varepsilon(x)=a+\varepsilon\cos(kx)
   \]
   (with \(|\varepsilon|\) so small that \(0<\alpha_\varepsilon<\tfrac12\)), one has
   \[
   \bigl(U_{\alpha_\varepsilon}^2-U_{2\alpha_\varepsilon}\bigr)e^{Zx}(x)
     =\varepsilon K_U(x)+O(\varepsilon^2),
   \tag{0.2}
   \]
   where
   \[
   \boxed{\
   K_U(x)=(\log Z)Z^{a-1}e^{Zx}\,
   \Re\!\left[\bigl((Z+ik)^{a+1}-Z^a(Z+ik)\bigr)e^{ikx}\right].
   \ }
   \tag{0.3}
   \]
   At \(x=0\), writing \(Z+ik=re^{i\theta}\) (\(r>Z\), \(\cos\theta=Z/r\)),
   \[
   \boxed{\
   K_U(0)=(\log Z)Z^{a-1}\bigl(\Re((Z+ik)^{a+1})-Z^{a+1}\bigr)
   =(\log Z)Z^{2a}
     \left(\frac{\cos((a+1)\theta)}{\cos^{a+1}\theta}-1\right)<0 .
   \ }
   \tag{0.4}
   \]
   The strict negativity holds for every \(a\in(0,1)\), \(Z>1\), \(k\ne0\); it follows from the reversed inequality
   \(\cos(\gamma\theta)<\cos^\gamma\theta\) for \(1<\gamma<2\) (Lemma 2.2).
4. Consequently, for every \(a\in(0,\tfrac12)\), \(k\ne0\), \(Z>1\), and every sufficiently small nonzero \(\varepsilon\), the constant-order group law fails for \(U_{\alpha_\varepsilon}\) already on the exponential mode \(e^{Zx}\). The sign of the leading defect is **opposite** to the frozen-order defect of `smy58ipnt/m8`:
   \[
   K_V(0)=(\log Z)Z^a\bigl(\Re((Z+ik)^a)-Z^a\bigr)>0
   \qquad(Z>1,\ 0<a<1).
   \tag{0.5}
   \]
   Moving the derivative from the right to the left of \(\mathcal W_{1-\alpha(\cdot)}\) raises the exponent \(a\) to \(a+1\) and reverses the sign of the first-order obstruction.
5. An **exact, non-asymptotic** step-order formula is also proved (Proposition 3.1): for \(0<a<b<\tfrac12\) and the step order \(\alpha=a\) on \(x<0\), \(b\) on \(x>0\),
   \[
   \bigl(U_\alpha^2-U_{2\alpha}\bigr)e^{Zx}(x)=
   \begin{cases}
   0,&x<0,\\[1ex]
   \displaystyle
   \frac{Z^b-Z^a}{\Gamma(1-b)}
     \bigl[x^{-b}-e^{Zx}Z^b\Gamma(1-b,Zx)\bigr]
   -\frac{b(Z^{b-1}-Z^{a-1})}{\Gamma(1-b)}x^{-b-1},
   &x>0.
   \end{cases}
   \tag{0.6}
   \]
   At \(a=\tfrac14\), \(b=\tfrac13\), \(Z=2\), \(x=1\) this equals
   \(-0.0029782728138853\ldots\ne0\), an explicit exact counterexample.
6. Explicit numerical sample for (0.2)–(0.4): at \(a=\tfrac14\), \(k=1\), \(Z=2\), \(x=0\),
   \[
   K_U(0)=-0.0373246873719988\ldots<0,\qquad
   K_V(0)=+0.0209633340060274\ldots>0.
   \]
   Direct high-precision quadrature at \(\varepsilon=10^{-4}\) gives
   \((U_{\alpha_\varepsilon}^2-U_{2\alpha_\varepsilon})e^{2x}(0)
    =-3.7347806207\times10^{-6}\), whose ratio to \(\varepsilon K_U(0)\) is
   \(1.0006194\ldots\).

What is **not** claimed: RH, any zero-set statement, any classification of all variable-order conventions, or any result for orders crossing integers. See Section 5.

---

## 1. Setup and elementary lemmas

### 1.1 Archived constant-order calculus

We recall from `smy578f5e/m8` (its Section 3) the class \(\mathfrak A\) of functions \(F\in C^\infty(\mathbb R)\) such that
\[
F^{(j)}(x)=O(e^{-N|x|})\quad(x\to-\infty)\quad\text{for all }N,j\ge0,
\tag{1.1}
\]
\[
\forall j\ge0\ \exists M_j\ge0:\qquad
F^{(j)}(x)=O\bigl((1+|x|)^{M_j}\bigr)\quad(x\to+\infty).
\tag{1.2}
\]
Every theta remainder \(F_{a,b}(x)=q_{a,b}(e^x)\) belongs to \(\mathfrak A\); in particular \(q(e^x)\) and \(r(e^x)\) do.

For \(\eta>0\) the Weyl fractional integral on the line is
\[
(\mathcal W_\eta F)(x)=\frac1{\Gamma(\eta)}
 \int_0^\infty w^{\eta-1}F(x-w)\,dw,
\qquad \mathcal W_0=\mathrm{Id},
\tag{1.3}
\]
and for \(c\in(0,1)\) the archived constant-order operator is
\[
\mathscr D_cF:=D_x\mathcal W_{1-c}F=\mathcal W_{1-c}D_xF
 =\frac1{\Gamma(1-c)}\int_0^\infty w^{-c}F'(x-w)\,dw .
\tag{1.4}
\]
We import the archived group law
\[
\mathscr D_\alpha\mathscr D_\beta F=\mathscr D_{\alpha+\beta}F
\qquad(\alpha,\beta\in\mathbb R,\ F\in\mathfrak A)
\tag{1.5}
\]
(of `smy578f5e/m8`, Lemma 3.2), and \(\mathcal W_\eta\mathfrak A\subset\mathfrak A\), \(D_x\mathcal W_\eta=\mathcal W_\eta D_x\). We will use (1.5) for \(\alpha=\beta=a\) with \(a\in(0,\tfrac12)\), in which case it also follows directly from (1.4) and the beta integral.

For \(Z>0\) put \(f_Z(x):=e^{Zx}\). Although \(f_Z\notin\mathfrak A\), all integrals in (1.3)–(1.4) converge absolutely on \(f_Z\) for \(0<c<1\), and
\[
\mathscr D_cf_Z(x)=Z^c f_Z(x),\qquad
\mathcal W_{1-c}f_Z(x)=Z^{c-1}f_Z(x).
\tag{1.6}
\]
More generally, for \(\lambda\in\mathbb C\) with \(\Re\lambda>0\), using the principal branch \(\log\lambda\),
\[
\mathscr D_c e^{\lambda x}=\lambda^c e^{\lambda x},
\qquad
\mathcal W_{1-c}e^{\lambda x}=\lambda^{c-1}e^{\lambda x}.
\tag{1.7}
\]
These are the standard gamma integral
\(\int_0^\infty w^{-c}e^{-\lambda w}dw=\Gamma(1-c)\lambda^{c-1}\)
valid for \(0<c<1\), \(\Re\lambda>0\).

### 1.2 Variable-order definitions

Let \(\alpha\in C^\infty(\mathbb R)\) satisfy
\[
0<\alpha_-:=\inf_{\mathbb R}\alpha(x)\le
\alpha_+:=\sup_{\mathbb R}\alpha(x)<1
\tag{1.8}
\]
and suppose all derivatives \(\alpha^{(j)}\) (\(j\ge1\)) are bounded. Define the pointwise variable-order Weyl integral
\[
\bigl(\mathcal W_{1-\alpha(\cdot)}F\bigr)(x)
 :=\frac1{\Gamma(1-\alpha(x))}
   \int_0^\infty w^{-\alpha(x)}F(x-w)\,dw .
\tag{1.9}
\]
Following `smy58ipnt/m8`, the **frozen-order** operator is
\[
V_\alpha F:=\mathcal W_{1-\alpha(\cdot)}D_xF
 =\frac1{\Gamma(1-\alpha(x))}
   \int_0^\infty w^{-\alpha(x)}F'(x-w)\,dw,
\tag{1.10}
\]
and the **forward** (derivative-outside) quantization studied here is
\[
\boxed{\ U_\alpha F:=D_x\bigl(\mathcal W_{1-\alpha(\cdot)}F\bigr).\ }
\tag{1.11}
\]
Both reduce to \(\mathscr D_c\) when \(\alpha(x)\equiv c\in(0,1)\).

### 1.3 Well-definedness on \(\mathfrak A\)

**Lemma 1.1.** Assume (1.8) and bounded \(\alpha^{(j)}\) for all \(j\ge1\).

1. \(\mathcal W_{1-\alpha(\cdot)}\) maps \(\mathfrak A\) into \(\mathfrak A\).
2. \(U_\alpha\) and \(V_\alpha\) map \(\mathfrak A\) into \(\mathfrak A\).
3. If \(\alpha\equiv c\in(0,1)\), then \(U_\alpha=V_\alpha=\mathscr D_c\) on \(\mathfrak A\).

**Proof.** (1) Fix \(x\in\mathbb R\). Near \(w=0\), \(F(x-w)\) is bounded and
\(\int_0^1 w^{-\alpha(x)}dw=(1-\alpha(x))^{-1}\le(1-\alpha_+)^{-1}<\infty\).
As \(w\to\infty\), \(x-w\to-\infty\), and (1.1) gives, for any \(N>\alpha_+\),
\(|F(x-w)|\le C_Ne^{-N|x-w|}=C_Ne^{-N(w-x)}\) for \(w\ge x\); this is integrable against \(w^{-\alpha(x)}\) because \(w^{-\alpha(x)}\le1\) for \(w\ge1\). Hence the integral converges absolutely.

For \(x\to-\infty\), \(w\ge0\) implies \(|x-w|=|x|+w\). Writing \(w\in[0,1]\) and \(w\ge1\),
\[
\int_0^1 w^{-\alpha(x)}|F(x-w)|\,dw
 \le C_Ne^{-N|x|}\int_0^1w^{-\alpha_+}dw,
\]
and
\[
\int_1^\infty w^{-\alpha(x)}|F(x-w)|\,dw
 \le C_N\int_1^\infty e^{-N(|x|+w)}\,dw,
\]
so the result is \(O(e^{-N|x|})\) for every \(N\). Derivatives in \(x\) differentiate \(F(x-w)\) or the kernel in \(\alpha(x)\); the latter produces factors \(\log w\) and bounded derivatives of \(\alpha\). Since
\(\int_0^1w^{-\alpha_+}|\log w|^m\,dw<\infty\) for every \(m\ge0\), the same \(O(e^{-N|x|})\) bounds hold for all derivatives. As \(x\to+\infty\), split \(w\in[0,2x+2]\) and \(w\ge2x+2\). On the first interval, \(F(x-w)=O((1+|x-w|)^M)=O((1+x)^M)\) and
\(\int_0^{2x+2}w^{-\alpha(x)}dw\le C(1+x)^{1-\alpha_-}\); on the second, \(x-w\le-x-2\) and (1.1) (say \(N=1\)) gives \(O(e^{-(w-x)})\), whose integral is bounded. Derivatives are treated identically, producing only polynomials. Hence \(\mathcal W_{1-\alpha(\cdot)}F\in\mathfrak A\).

(2) \(U_\alpha F=D_x(\mathcal W_{1-\alpha(\cdot)}F)\) and \(D_x\mathfrak A\subset\mathfrak A\); \(V_\alpha F=\mathcal W_{1-\alpha(\cdot)}(D_xF)\) and \(D_xF\in\mathfrak A\). Part (3) is (1.4). \(\square\)

### 1.4 The commutator decomposition and mode calculus

**Lemma 1.2 (commutator decomposition).** For \(\alpha\) as in (1.8) and \(F\in\mathfrak A\) (or \(F=e^{\lambda x}\) with \(\Re\lambda>0\)),
\[
\boxed{\ U_\alpha F=V_\alpha F+\alpha'(x)N_\alpha F,\ }
\tag{1.12}
\]
where
\[
(N_\alpha F)(x)
 :=\frac1{\Gamma(1-\alpha(x))}
   \int_0^\infty w^{-\alpha(x)}
     \bigl(\psi(1-\alpha(x))-\log w\bigr)F(x-w)\,dw,
\tag{1.13}
\]
and \(\psi=\Gamma'/\Gamma\) is the digamma function. On \(e^{\lambda x}\) (\(\Re\lambda>0\)),
\[
N_\alpha e^{\lambda x}(x)
 =(\log\lambda)\,\lambda^{\alpha(x)-1}e^{\lambda x}.
\tag{1.14}
\]

**Proof.** Write \(K(\beta,w)=w^{-\beta}/\Gamma(1-\beta)\). Since
\(\partial_\beta\log K(\beta,w)=-\log w+\psi(1-\beta)\), we have
\[
\partial_\beta K(\beta,w)=K(\beta,w)\bigl(\psi(1-\beta)-\log w\bigr).
\tag{1.15}
\]
Differentiating (1.9) in \(x\),
\[
D_x\frac1{\Gamma(1-\alpha(x))}\int_0^\infty w^{-\alpha(x)}F(x-w)\,dw
 =\frac1{\Gamma(1-\alpha(x))}\int_0^\infty w^{-\alpha(x)}F'(x-w)\,dw
  +\alpha'(x)\frac1{\Gamma(1-\alpha(x))}\int_0^\infty
   w^{-\alpha(x)}\bigl(\psi(1-\alpha(x))-\log w\bigr)F(x-w)\,dw .
\]
The first term is \(V_\alpha F\), the second is \(\alpha' N_\alpha F\). For \(F\in\mathfrak A\), differentiation under the integral is justified by dominated convergence with the estimates of Lemma 1.1; for \(F=e^{\lambda x}\), \(\Re\lambda>0\), the integrals converge absolutely because \(|e^{\lambda(x-w)}|=e^{\Re\lambda(x-w)}\) decays exponentially at \(w\to\infty\) and \(w^{-\alpha}|\log w|\) is integrable near \(w=0\). Formula (1.14) follows from
\[
\int_0^\infty w^{-\beta}e^{-\lambda w}\bigl(\psi(1-\beta)-\log w\bigr)\,dw
 =\Gamma(1-\beta)\lambda^{\beta-1}\log\lambda,
\tag{1.16}
\]
obtained by differentiating
\(\int_0^\infty w^{-\beta}e^{-\lambda w}dw=\Gamma(1-\beta)\lambda^{\beta-1}\)
with respect to \(\beta\) and using \(\partial_\beta\bigl(\Gamma(1-\beta)\lambda^{\beta-1}\bigr)
=\Gamma(1-\beta)\lambda^{\beta-1}(\log\lambda-\psi(1-\beta))\). \(\square\)

**Lemma 1.3 (mode formulas on finite exponential sums).** Let \(\Lambda\subset\{\Re\lambda>0\}\) be finite and \(F=\sum_{\lambda\in\Lambda}c_\lambda e^{\lambda x}\). Then for \(\alpha\) as in (1.8),
\[
V_\alpha F(x)=\sum_{\lambda\in\Lambda}c_\lambda\lambda^{\alpha(x)}e^{\lambda x},
\tag{1.17}
\]
\[
U_\alpha F(x)=\sum_{\lambda\in\Lambda}c_\lambda
 e^{\lambda x}\lambda^{\alpha(x)}
 \left(1+\frac{\alpha'(x)\log\lambda}{\lambda}\right),
\tag{1.18}
\]
\[
N_\alpha F(x)=\sum_{\lambda\in\Lambda}c_\lambda
 (\log\lambda)\lambda^{\alpha(x)-1}e^{\lambda x}.
\tag{1.19}
\]
All powers use the principal logarithm of \(\lambda\) (well defined since \(\Re\lambda>0\)).

**Proof.** By linearity and the definitions,
\(\mathcal W_{1-\alpha(\cdot)}e^{\lambda x}
 =\lambda^{\alpha(x)-1}e^{\lambda x}\)
(from \(\int_0^\infty w^{-\beta}e^{-\lambda w}dw=\Gamma(1-\beta)\lambda^{\beta-1}\)).
Then \(V_\alpha e^{\lambda x}=\mathcal W_{1-\alpha(\cdot)}D_xe^{\lambda x}
 =\lambda^{\alpha(x)}e^{\lambda x}\), and
\[
U_\alpha e^{\lambda x}
 =D_x\bigl(\lambda^{\alpha(x)-1}e^{\lambda x}\bigr)
 =\lambda^{\alpha(x)-1}e^{\lambda x}
   \bigl(\lambda+\alpha'(x)\log\lambda\bigr),
\]
which gives (1.18). Formula (1.19) is Lemma 1.2 and (1.14). \(\square\)

**Remark 1.4.** For real \(\lambda=Z>0\), (1.18) is exactly the formula \(U_\alpha f_Z(x)=Z^{\alpha(x)}e^{Zx}(1+\alpha'(x)\log Z/Z)\) displayed in `smy58ipnt/m8`, Section 6 item 1. Its complex-\(\lambda\) extension (1.18) is needed to apply \(U_\alpha\) and \(\mathscr D_\alpha\) to products \(h(x)e^{Zx}\) with \(h=\cos(kx)\). On modes (1.18) is not a scalar multiple of \(e^{\lambda x}\) unless \(\alpha'=0\), so \(U_\alpha\) has no scalar Mellin multiplier for nonconstant \(\alpha\).

---

## 2. First-order defect for smooth cosine order

Fix \(a\in(0,\tfrac12)\), \(k\ne0\), and let
\[
h(x):=\cos(kx),\qquad
\alpha_\varepsilon(x):=a+\varepsilon h(x).
\tag{2.1}
\]
Choose \(|\varepsilon|<\varepsilon_a:=\min(a,\tfrac12-a)\). Then \(0<\alpha_\varepsilon(x)<\tfrac12\) and \(0<2\alpha_\varepsilon(x)<1\), so both \(U_{\alpha_\varepsilon}\) and \(U_{2\alpha_\varepsilon}\) are defined by (1.9)–(1.11) with orders in \((0,1)\).

For constant \(a\in(0,1)\), let \(L_a\) denote the order derivative of the archived operator on exponential sums:
\[
L_ae^{\lambda x}:=(\partial_\gamma\mathscr D_\gamma e^{\lambda x})|_{\gamma=a}
 =(\log\lambda)\lambda^a e^{\lambda x}
 \qquad(\Re\lambda>0),
\tag{2.2}
\]
and let \(N_a\) be (1.13) with \(\alpha\equiv a\). Note \(L_a=N_aD_x\) on exponential sums, and
\[
L_af_Z=(\log Z)Z^af_Z,\qquad
N_af_Z=(\log Z)Z^{a-1}f_Z .
\tag{2.3}
\]
Let \(M_h\) be multiplication by \(h\), and put
\[
A_1:=M_hL_a+M_{h'}N_a .
\tag{2.4}
\]

### 2.1 First-order expansion of the two operators

**Lemma 2.1.** On any finite exponential sum \(F\in\operatorname{span}\{e^{\lambda x}:\Re\lambda>0\}\), uniformly for \(x\) in compact subsets of \(\mathbb R\),
\[
U_{\alpha_\varepsilon}F
 =\mathscr D_aF+\varepsilon A_1F+O(\varepsilon^2),
\tag{2.5}
\]
\[
U_{2\alpha_\varepsilon}F
 =\mathscr D_{2a}F+\varepsilon B_1F+O(\varepsilon^2),
\qquad
B_1:=2M_hL_{2a}+2M_{h'}N_{2a}.
\tag{2.6}
\]

**Proof.** For a single mode \(e^{\lambda x}\), (1.18) gives
\[
U_{\alpha_\varepsilon}e^{\lambda x}
 =e^{\lambda x}\lambda^{a+\varepsilon h(x)}
   \left(1+\varepsilon h'(x)\frac{\log\lambda}{\lambda}\right).
\]
Since \(\lambda^{a+\varepsilon h(x)}
 =\lambda^a\exp(\varepsilon h(x)\log\lambda)
 =\lambda^a\bigl(1+\varepsilon h(x)\log\lambda+O(\varepsilon^2)\bigr)\),
we obtain
\[
U_{\alpha_\varepsilon}e^{\lambda x}
 =e^{\lambda x}\lambda^a
  \left(1+\varepsilon h(x)\log\lambda
       +\varepsilon h'(x)\frac{\log\lambda}{\lambda}
       +O(\varepsilon^2)\right)
 =\mathscr D_ae^{\lambda x}
  +\varepsilon\bigl(h(x)L_a+h'(x)N_a\bigr)e^{\lambda x}
  +O(\varepsilon^2).
\]
This is (2.5) on modes, hence on finite sums. For \(2\alpha_\varepsilon=2a+2\varepsilon h(x)\) and \((2\alpha_\varepsilon)'=2\varepsilon h'(x)\), the identical computation gives (2.6). The \(O(\varepsilon^2)\) constants are uniform on compact \(x\)-sets because all \(\lambda\) occurring are finite in number and \(|\lambda^{\alpha_\varepsilon(x)}|\) is bounded there. \(\square\)

### 2.2 Defect coefficient

**Theorem 2.2 (general first-order coefficient).** Let \(a\in(0,\tfrac12)\), \(k\ne0\), \(h=\cos(kx)\), \(Z>0\). Then
\[
\bigl(U_{\alpha_\varepsilon}^2-U_{2\alpha_\varepsilon}\bigr)f_Z(x)
 =\varepsilon K_U(x)+O(\varepsilon^2),
\tag{2.7}
\]
uniformly for \(x\) in compact sets, with
\[
\boxed{\
K_U(x)=(\mathscr D_aA_1-A_1\mathscr D_a)f_Z(x)
\ }
\tag{2.8}
\]
and equivalently
\[
K_U(x)=(\log Z)\Bigl[
 Z^a\mathscr D_a(he^{Z\cdot})(x)
 +Z^{a-1}\mathscr D_a(h'e^{Z\cdot})(x)
 -h(x)Z^{2a}e^{Zx}
 -h'(x)Z^{2a-1}e^{Zx}\Bigr].
\tag{2.9}
\]
For \(h=\cos(kx)\) this is
\[
\boxed{\
K_U(x)=(\log Z)Z^{a-1}e^{Zx}\,
\Re\!\left[\bigl((Z+ik)^{a+1}-Z^a(Z+ik)\bigr)e^{ikx}\right].
\ }
\tag{2.10}
\]

**Proof.** First compute \(U_{\alpha_\varepsilon}f_Z\). By (1.18), with \(\alpha_\varepsilon=a+\varepsilon h\),
\[
g_\varepsilon(x):=U_{\alpha_\varepsilon}f_Z(x)
 =Z^{\alpha_\varepsilon(x)}e^{Zx}
   \left(1+\alpha_\varepsilon'(x)\frac{\log Z}{Z}\right).
\]
Expanding in \(\varepsilon\),
\[
g_\varepsilon=F_0+\varepsilon F_1+\varepsilon^2R_\varepsilon,
\tag{2.11}
\]
where
\[
F_0=\mathscr D_af_Z=Z^af_Z\in\operatorname{span}\{e^{Zx}\},\qquad
F_1=A_1f_Z\in\operatorname{span}\{e^{(Z\pm ik)x}\},
\tag{2.12}
\]
and \(R_\varepsilon\) is bounded, together with its first two \(y\)-derivatives, by \(C e^{Zy}\) for \(y\le x_0+1\) uniformly for small \(\varepsilon\) and \(x_0\) in a fixed compact set. (This follows directly from the smooth explicit formula for \(g_\varepsilon\): the \(\varepsilon\)-Taylor remainder of \(Z^{a+\varepsilon h}(1+\varepsilon h'\log Z/Z)\) has bounded coefficients times \(e^{Zy}\).)

We claim that \(U_{\alpha_\varepsilon}R_\varepsilon(x)\) is bounded uniformly for small \(\varepsilon\) and \(x\) in a fixed compact set. Indeed, by (1.12),
\[
U_{\alpha_\varepsilon}R_\varepsilon
 =V_{\alpha_\varepsilon}R_\varepsilon+\alpha_\varepsilon' N_{\alpha_\varepsilon}R_\varepsilon.
\]
In \(V_{\alpha_\varepsilon}R_\varepsilon(x)\), the integral
\(\int_0^\infty w^{-\alpha_\varepsilon(x)}\partial_yR_\varepsilon(x-w)\,dw\)
converges absolutely uniformly in \(\varepsilon\): near \(w=0\), \(w^{-\alpha_\varepsilon(x)}\) is integrable since \(\alpha_\varepsilon\le\tfrac12\); for large \(w\), \(x-w\to-\infty\) and
\(|\partial_yR_\varepsilon(x-w)|\le Ce^{Z(x-w)}\) decays exponentially. The same estimate with the additional factor \(|\psi(1-\alpha_\varepsilon(x))-\log w|\) (integrable near \(0\) against \(w^{-1/2}\), and harmless at infinity) bounds \(N_{\alpha_\varepsilon}R_\varepsilon\). Thus \(U_{\alpha_\varepsilon}R_\varepsilon(x)=O(1)\).

Now apply \(U_{\alpha_\varepsilon}\) to (2.11). Since \(F_0,F_1\) are finite exponential sums, Lemma 2.1 applies to them:
\[
\begin{aligned}
U_{\alpha_\varepsilon}^2f_Z(x)
 &=U_{\alpha_\varepsilon}F_0(x)
   +\varepsilon U_{\alpha_\varepsilon}F_1(x)
   +\varepsilon^2U_{\alpha_\varepsilon}R_\varepsilon(x)\\
 &=\bigl(\mathscr D_aF_0(x)+\varepsilon A_1F_0(x)+O(\varepsilon^2)\bigr)
   +\varepsilon\bigl(\mathscr D_aF_1(x)+O(\varepsilon)\bigr)
   +\varepsilon^2O(1)\\
 &=\mathscr D_a^2f_Z(x)
   +\varepsilon\bigl(A_1\mathscr D_af_Z+\mathscr D_aA_1f_Z\bigr)(x)
   +O(\varepsilon^2).
\end{aligned}
\]
By the archived group law \(\mathscr D_a^2=\mathscr D_{2a}\). Subtracting (2.6),
\[
\bigl(U_{\alpha_\varepsilon}^2-U_{2\alpha_\varepsilon}\bigr)f_Z
 =\varepsilon\bigl(A_1\mathscr D_a+\mathscr D_aA_1-B_1\bigr)f_Z+O(\varepsilon^2).
\tag{2.13}
\]
On \(f_Z\), by (2.3),
\[
B_1f_Z=2h(\log Z)Z^{2a}f_Z+2h'(\log Z)Z^{2a-1}f_Z,
\tag{2.14}
\]
while
\[
A_1\mathscr D_af_Z=Z^aA_1f_Z
 =(\log Z)\bigl(hZ^{2a}+h'Z^{2a-1}\bigr)f_Z.
\tag{2.15}
\]
Thus \(B_1f_Z=2A_1\mathscr D_af_Z\), so (2.13) becomes
\[
\bigl(U_{\alpha_\varepsilon}^2-U_{2\alpha_\varepsilon}\bigr)f_Z
 =\varepsilon(\mathscr D_aA_1-A_1\mathscr D_a)f_Z+O(\varepsilon^2),
\]
which is (2.8). To get (2.9), use
\[
\mathscr D_aA_1f_Z
 =(\log Z)\bigl[Z^a\mathscr D_a(hf_Z)+Z^{a-1}\mathscr D_a(h'f_Z)\bigr]
\]
and subtract (2.15).

Finally, let \(h(x)=\cos(kx)=\tfrac12(e^{ikx}+e^{-ikx})\). Then
\(h'(x)=\tfrac{ik}{2}(e^{ikx}-e^{-ikx})\), and by (1.7),
\[
\mathscr D_a(hf_Z)(x)
 =\frac{e^{Zx}}{2}\Bigl[(Z+ik)^ae^{ikx}+(Z-ik)^ae^{-ikx}\Bigr],
\tag{2.16}
\]
\[
\mathscr D_a(h'f_Z)(x)
 =\frac{e^{Zx}}{2}(ik)\Bigl[(Z+ik)^ae^{ikx}-(Z-ik)^ae^{-ikx}\Bigr].
\tag{2.17}
\]
Substituting into (2.9) and collecting the coefficients of \(e^{ikx}\) and \(e^{-ikx}\), the coefficient of \(e^{ikx}\) is
\[
\frac{(\log Z)Z^{a-1}e^{Zx}}2\Bigl[(Z+ik)^{a+1}-Z^a(Z+ik)\Bigr],
\]
and the coefficient of \(e^{-ikx}\) is its complex conjugate. Their sum is (2.10). \(\square\)

### 2.3 Value at \(x=0\) and sign reversal

**Lemma 2.2 (reverse cosine inequality).** Let \(1<\gamma<2\) and \(0<|\theta|<\pi/2\). Then
\[
\cos(\gamma\theta)<\cos^\gamma\theta .
\tag{2.18}
\]
(When \(\gamma|\theta|\ge\pi/2\), the left side is \(\le0< \cos^\gamma\theta\), so the assertion includes that case.)

**Proof.** By evenness assume \(0<\theta<\pi/2\). If \(\gamma\theta\ge\pi/2\), the numerator is non-positive. Otherwise \(\gamma\theta<\pi/2\) and we may take logarithms. Define
\[
g(t):=\log\cos(t\theta)-t\log\cos\theta,
 \qquad 1\le t\le\gamma .
\]
Then
\[
g''(t)=-\theta^2\sec^2(t\theta)<0,\qquad
g(1)=0,\qquad
g'(1)=-\theta\tan\theta-\log\cos\theta .
\]
Put \(q(\theta):=\theta\tan\theta+\log\cos\theta\). Then \(q(0)=0\) and
\[
q'(\theta)=\tan\theta+\theta\sec^2\theta-\tan\theta
 =\theta\sec^2\theta>0,
\]
so \(q(\theta)>0\) for \(\theta>0\). Hence \(g'(1)=-q(\theta)<0\). Since \(g''<0\), \(g'\) is strictly decreasing on \([1,\gamma]\), so \(g'<0\) and therefore \(g(t)<g(1)=0\) for every \(t\in(1,\gamma]\). Taking \(t=\gamma\) and exponentiating gives (2.18). \(\square\)

**Theorem 2.3 (sign reversal).** Let \(a\in(0,1)\), \(Z>1\), \(k\ne0\), and write
\[
Z+ik=re^{i\theta}\qquad(r=\sqrt{Z^2+k^2}>Z,\quad \cos\theta=Z/r,\quad 0<|\theta|<\pi/2).
\tag{2.19}
\]
Then
\[
K_U(0)=(\log Z)Z^{a-1}\bigl(\Re((Z+ik)^{a+1})-Z^{a+1}\bigr)
 =(\log Z)Z^{2a}
 \left(\frac{\cos((a+1)\theta)}{\cos^{a+1}\theta}-1\right)<0 .
\tag{2.20}
\]
In particular, if \(a\in(0,\tfrac12)\) and \(|\varepsilon|<\min(a,\tfrac12-a)\), then with \(\alpha_\varepsilon=a+\varepsilon\cos(kx)\) and all \(x\) in compact sets,
\[
\bigl(U_{\alpha_\varepsilon}^2-U_{2\alpha_\varepsilon}\bigr)e^{Zx}(x)
 =\varepsilon K_U(x)+O(\varepsilon^2),
\tag{2.21}
\]
and at \(x=0\) there is \(\varepsilon_0>0\) such that for every \(0<|\varepsilon|<\varepsilon_0\) (and \(|\varepsilon|<\min(a,\tfrac12-a)\)),
\[
\bigl(U_{\alpha_\varepsilon}^2-U_{2\alpha_\varepsilon}\bigr)e^{Zx}(0)\ne0
\quad\text{with sign }-\operatorname{sgn}(\varepsilon).
\tag{2.22}
\]
Thus the constant-order group law fails for \(U_{\alpha_\varepsilon}\).

**Proof.** From (2.10) at \(x=0\),
\[
K_U(0)=(\log Z)Z^{a-1}\Re\bigl((Z+ik)^{a+1}-Z^a(Z+ik)\bigr).
\]
Since \(Z\in\mathbb R\), \(\Re(Z^a(Z+ik))=Z^a Z=Z^{a+1}\), giving the first equality in (2.20). With \(Z+ik=re^{i\theta}\) and \(r\cos\theta=Z\),
\[
\Re((Z+ik)^{a+1})=r^{a+1}\cos((a+1)\theta),\qquad
Z^{a+1}=r^{a+1}\cos^{a+1}\theta.
\]
Hence
\[
K_U(0)=(\log Z)Z^{a-1}r^{a+1}
 \bigl[\cos((a+1)\theta)-\cos^{a+1}\theta\bigr].
\]
Since \(Z^{a-1}r^{a+1}=Z^{2a}\cos^{-(a+1)}\theta\), this gives the second equality in (2.20). Because \(a+1\in(1,2)\), Lemma 2.2 with \(\gamma=a+1\) shows that the bracket is strictly negative. Also \(\log Z>0\) and \(Z^{2a}>0\), so \(K_U(0)<0\). Now (2.21) is Theorem 2.2. Since \(K_U(0)\ne0\), (2.21) at \(x=0\) yields
\((U_{\alpha_\varepsilon}^2-U_{2\alpha_\varepsilon})e^{Zx}(0)
 =\varepsilon K_U(0)(1+o(1))\) as \(\varepsilon\to0\); choosing \(\varepsilon_0>0\) so that \(|o(1)|<\tfrac12\) gives (2.22). \(\square\)

**Comparison with the frozen-order quantization.** By `smy58ipnt/m8`, Theorem 3.1, for \(V_\alpha\) one has
\[
\bigl(V_{\alpha_\varepsilon}^2-V_{2\alpha_\varepsilon}\bigr)e^{Zx}(0)
 =\varepsilon K_V(0)+O(\varepsilon^2),
\qquad
K_V(0)=(\log Z)Z^a\bigl(\Re((Z+ik)^a)-Z^a\bigr)>0
\tag{2.23}
\]
for \(Z>1\), \(0<a<1\), because \(\Re((Z+ik)^a)=r^a\cos(a\theta)>r^a\cos^a\theta=Z^a\) (the opposite cosine inequality for \(0<a<1\)). Thus both natural placements \(V_\alpha=\mathcal W_{1-\alpha(\cdot)}D_x\) and \(U_\alpha=D_x\mathcal W_{1-\alpha(\cdot)}\) fail the constant-order group law, but their first-order defects at \(x=0\) have **opposite signs**. Algebraically, replacing \(V\) by \(U\) replaces the exponent \(a\) by \(a+1\) in the real-part difference; the inequality \(\Re((Z+ik)^\gamma)>Z^\gamma\) holds for \(0<\gamma<1\) and reverses for \(1<\gamma<2\).

### 2.4 Failure on the theta-remainder class \(\mathfrak A\)

**Corollary 2.4.** Fix \(a\in(0,\tfrac12)\), \(k\ne0\), \(Z>1\), \(\delta>0\), and
\[
F_\delta(x):=e^{Zx}\exp(-\delta e^x-\delta e^{-x})\in\mathfrak A .
\tag{2.24}
\]
Then for every small nonzero \(\varepsilon\) with \(0<\alpha_\varepsilon<\tfrac12\),
\[
\lim_{\delta\downarrow0}
 \bigl(U_{\alpha_\varepsilon}^2F_\delta
      -U_{2\alpha_\varepsilon}F_\delta\bigr)(0)
 =\bigl(U_{\alpha_\varepsilon}^2f_Z
      -U_{2\alpha_\varepsilon}f_Z\bigr)(0)\ne0.
\tag{2.25}
\]
Hence, for such \(\varepsilon\), there is \(\delta_0>0\) with the defect on \(F_\delta\) nonzero for all \(0<\delta<\delta_0\). In particular the group-law failure occurs on \(\mathfrak A\) itself.

**Proof.** \(F_\delta\in\mathfrak A\) by the same argument as `smy58ipnt/m8`, Corollary 2.3: at \(-\infty\), \(\exp(-\delta e^{-x})\) decays faster than any exponential; at \(+\infty\), \(\exp(-\delta e^x)\) decays faster than any power; derivatives have the same properties. As \(\delta\downarrow0\), \(F_\delta^{(j)}(y)\to Z^je^{Zy}\) locally uniformly on bounded \(y\)-sets, and for \(0<\delta\le1\) the derivatives of \(F_\delta\) on \((-\infty,0]\) are dominated by \(C_Ne^{Zy}(1+e^{-y})^m\) times super-exponentially decaying factors, which is integrable against the kernels in (1.9) and (1.12). Applying (1.9), differentiating in \(x\), and applying (1.12) twice, dominated convergence for fixed \(x=0\) gives \(U_{\alpha_\varepsilon}F_\delta\to U_{\alpha_\varepsilon}f_Z\) and \(U_{\alpha_\varepsilon}^2F_\delta\to U_{\alpha_\varepsilon}^2f_Z\) at \(x=0\), and similarly for \(U_{2\alpha_\varepsilon}\). The limit is nonzero by Theorem 2.3. \(\square\)

---

## 3. Exact step-order formula (non-asymptotic counterexample)

**Proposition 3.1.** Let \(0<a<b<\tfrac12\), let
\[
\alpha(x)=\begin{cases}a,&x<0,\\ b,&x>0,\end{cases}
\tag{3.1}
\]
and let \(Z>0\). Then, with complete upper incomplete gamma \(\Gamma(s,u)=\int_u^\infty t^{s-1}e^{-t}dt\),
\[
\boxed{\
\bigl(U_\alpha^2-U_{2\alpha}\bigr)e^{Zx}(x)
 =\begin{cases}
 0,&x<0,\\[1ex]
 \displaystyle
 \frac{Z^b-Z^a}{\Gamma(1-b)}
   \bigl[x^{-b}-e^{Zx}Z^b\Gamma(1-b,Zx)\bigr]
 -\frac{b(Z^{b-1}-Z^{a-1})}{\Gamma(1-b)}x^{-b-1},
 &x>0.
 \end{cases}
\ }
\tag{3.2}
\]
At \(a=\tfrac14\), \(b=\tfrac13\), \(Z=2\), \(x=1\) the right-hand side equals
\[
-0.0029782728138853\ldots\ne0 .
\tag{3.3}
\]

**Proof.** For \(x\ne0\), \(\alpha\) is constant near \(x\), and
\[
\bigl(\mathcal W_{1-\alpha(\cdot)}f_Z\bigr)(x)
 =Z^{\alpha(x)-1}e^{Zx},\qquad x\ne0.
\tag{3.4}
\]
This function has a jump at \(0\) of size
\[
J_W:=Z^{b-1}-Z^{a-1}.
\]
Hence, distributionally,
\[
U_\alpha f_Z=h+J_W\delta_0,\qquad
h(x):=Z^{\alpha(x)}e^{Zx}.
\tag{3.5}
\]
Here \(h\) itself has a jump \(J_h:=Z^b-Z^a\) at \(0\) (and is smooth away from \(0\)).

For \(x<0\), the integral defining \(\mathcal W_{1-\alpha(\cdot)}(h+J_W\delta_0)(x)\) only samples \(y=x-w<0\), where the delta at \(0\) does not contribute and \(h(y)=Z^ae^{Zy}\). Hence
\[
(U_\alpha^2f_Z)(x)=D_x\bigl(Z^{a-1}e^{Zx}\bigr)
 =Z^{2a}e^{Zx}=(\mathscr D_{2a}f_Z)(x)
 =(U_{2\alpha}f_Z)(x),
\]
so the defect is \(0\) for \(x<0\).

For \(x>0\), the order at \(x\) is \(b\), and
\[
\bigl(\mathcal W_{1-\alpha(\cdot)}(h+J_W\delta_0)\bigr)(x)
 =\frac1{\Gamma(1-b)}
 \left[
 \int_0^x w^{-b}Z^be^{Z(x-w)}\,dw
 +\int_x^\infty w^{-b}Z^ae^{Z(x-w)}\,dw
 +J_W x^{-b}
 \right].
\tag{3.6}
\]
Indeed, \(y=x-w>0\) for \(0<w<x\), where \(h(y)=Z^be^{Zy}\); \(y<0\) for \(w>x\), where \(h(y)=Z^ae^{Zy}\); and \(\delta_0(x-w)=\delta(w-x)\) contributes \(x^{-b}\) (times \(J_W\)). Differentiating (3.6) in \(x\) and using that the \(w\)-integrals vanish at infinity gives
\[
\begin{aligned}
(U_\alpha^2f_Z)(x)
 =\frac1{\Gamma(1-b)}\Big[
 &Z^{b+1}\int_0^x w^{-b}e^{Z(x-w)}\,dw
 +Z^{a+1}\int_x^\infty w^{-b}e^{Z(x-w)}\,dw\\
 &+(Z^b-Z^a)x^{-b}
 -bJ_Wx^{-b-1}\Big].
\end{aligned}
\tag{3.7}
\]
Using
\[
\int_0^xw^{-b}e^{-Zw}dw=Z^{b-1}\gamma(1-b,Zx),\qquad
\int_x^\infty w^{-b}e^{-Zw}dw=Z^{b-1}\Gamma(1-b,Zx),
\tag{3.8}
\]
where \(\gamma(s,u)=\Gamma(s)-\Gamma(s,u)\) is the lower incomplete gamma, (3.7) becomes
\[
(U_\alpha^2f_Z)(x)
 =\frac{e^{Zx}}{\Gamma(1-b)}
 \bigl[Z^{2b}\gamma(1-b,Zx)
       +Z^{a+b}\Gamma(1-b,Zx)\bigr]
 +\frac{(Z^b-Z^a)x^{-b}-bJ_Wx^{-b-1}}{\Gamma(1-b)}.
\tag{3.9}
\]
On the other hand, for \(x>0\), \(U_{2\alpha}f_Z=\mathscr D_{2b}f_Z=Z^{2b}e^{Zx}\), and
\[
Z^{2b}e^{Zx}
 =\frac{e^{Zx}}{\Gamma(1-b)}Z^{2b}
   \bigl[\gamma(1-b,Zx)+\Gamma(1-b,Zx)\bigr].
\tag{3.10}
\]
Subtracting (3.10) from (3.9) and using
\(Z^{a+b}-Z^{2b}=-Z^b(Z^b-Z^a)\) gives
\[
(U_\alpha^2-U_{2\alpha})f_Z(x)
 =\frac{Z^b-Z^a}{\Gamma(1-b)}
   \bigl[x^{-b}-e^{Zx}Z^b\Gamma(1-b,Zx)\bigr]
 -\frac{bJ_W}{\Gamma(1-b)}x^{-b-1},
\]
which is (3.2). The numerical value (3.3) is a direct evaluation of the elementary expression (3.2). \(\square\)

**Remark 3.2.** For the frozen-order quantization \(V_\alpha\), the step-order defect is the first term of (3.2) alone (with the same \(Z^b-Z^a\)), which is exactly `smy58ipnt/m8`, Theorem 2.1. The additional term
\(-b(Z^{b-1}-Z^{a-1})x^{-b-1}/\Gamma(1-b)\)
comes from the jump \(J_W\) of the variable-order integral \(\mathcal W_{1-\alpha(\cdot)}f_Z\) at \(x=0\), which is invisible to \(V_\alpha\) acting first on \(f_Z\). It reflects the order derivative \(\alpha'(x)=\delta_0\) in the commutator formula (1.12).

---

## 4. Deterministic numerical corroboration

The companion script `verify.py` uses fixed sample points, fixed quadrature splits, and fixed tolerances (mpmath at 40 decimal digits). It checks:

1. the complex-exponential mode identities (1.7), (1.17)–(1.19) for the constant-order, frozen-order, and forward-order operators;
2. the commutator identity (1.12) on exponential modes;
3. the first-order coefficient formula (2.9)–(2.10) at \(x=0\) and at a nonzero sample \(x\) against direct high-precision quadrature of the two-stage operator \(U_{\alpha_\varepsilon}^2\) for \(\varepsilon=10^{-2},10^{-3},10^{-4}\), including convergence of the quotient by \(\varepsilon\);
4. the strict negativity of \(K_U(0)\) and strict positivity of \(K_V(0)\) on a fixed grid of \((a,Z,k)\);
5. the reverse cosine inequality (2.18);
6. the explicit values quoted in the summary (\(K_U(0)\), \(K_V(0)\), and the direct defect at \(\varepsilon=10^{-4}\));
7. the exact step-order formula (3.2) against direct evaluation of (3.7) for several \((a,b,Z,x)\), and the explicit nonzero value (3.3);
8. the constant-order group-law sanity check \(Z^cZ^d=Z^{c+d}\).

The saved output is `verify_output.txt`, ending in `ALL CHECKS PASSED`. These computations corroborate, but are not part of, the proofs.

---

## 5. Scope, limitations, and what is not claimed

1. **One alternative quantization only.** We treat \(U_\alpha=D_x\mathcal W_{1-\alpha(\cdot)}\) for smooth \(0<\alpha(x)<1\). We do not classify variable-order operators in which the order enters a Caputo derivative kernel in another way, nor Riemann–Liouville/Caputo derivatives with the derivative taken before the integral with a different normalization. The conclusion is that this canonical alternative placement does not restore the constant-order group law; it is not a no-go theorem for all variable-order constructions.
2. **Order range.** We stay in \(0<\alpha(x)<1\) (and \(2\alpha(x)<1\) when composing \(U_\alpha^2\) with \(U_{2\alpha}\)). Variable orders crossing integers would require separate conventions for the branch of \((-s/2)^\alpha\) and Hadamard finite-part subtractions; they are not treated here.
3. **No RH or zero-set assertion.** The exponential modes and the class \(\mathfrak A\) are the same test objects used in the archived theta-kernel calculus, but nothing here proves RH, locates zeros of \(\zeta\), or asserts positivity/negativity of any zeta observable.
4. **The mode formula for real positive exponents is not new.** Formula (1.18) for \(\lambda=Z>0\) was already displayed in `smy58ipnt/m8`, Section 6 item 1. The new results are the commutator decomposition, the first-order defect coefficient \(K_U(x)\), the sign-reversal theorem at \(x=0\), and the exact step-order formula (3.2).
5. **Numerical verification is finite.** The script samples finitely many points and quadratures; it corroborates the formulas but does not certify any infinite statement.
6. **No literature-priority claim is made.** Gamma/digamma/incomplete-gamma identities, the elementary cosine inequalities, and distributional differentiation of piecewise smooth functions are standard; the contribution is their exact application to the variable-order theta-kernel calculus left open by `smy58ipnt/m8`.

---

## 6. Bottom line

For the forward variable-order quantization \(U_\alpha=D_x\mathcal W_{1-\alpha(\cdot)}\) on exponential modes, the constant-order group law fails for every smooth nonconstant cosine perturbation \(\alpha_\varepsilon(x)=a+\varepsilon\cos(kx)\). At \(x=0\) the first-order defect is
\[
\bigl(U_{\alpha_\varepsilon}^2-U_{2\alpha_\varepsilon}\bigr)e^{Zx}(0)
 =\varepsilon(\log Z)Z^{a-1}
   \bigl(\Re((Z+ik)^{a+1})-Z^{a+1}\bigr)+O(\varepsilon^2),
\]
which is strictly negative for \(Z>1\), \(a\in(0,1)\), \(k\ne0\), in contrast with the strictly positive frozen-order defect \(K_V(0)\) of `smy58ipnt/m8`. The exact step-order defect (3.2) gives the same obstruction without asymptotics. The two canonical variable-order placements of the derivative therefore both break the one-parameter group, with opposite leading signs at the symmetric point \(x=0\).
