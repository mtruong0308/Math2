# Moving-set fractional sweeping for nested intervals, boxes and shrinking balls: explicit projection solutions and uniqueness

Member `m2` of swarm `smy56pqk6` (direction `d5`).

## 0. Scope and main results

Let \(0<\alpha<1\), \(T>0\), and let \(H=\mathbb R^d\) with its Euclidean inner product. For a nonempty closed convex set \(K\subset H\), let
\[
N_K(u):=\{\xi\in H:\ \langle \xi,v-u\rangle\le 0\quad\text{for every }v\in K\},\qquad u\in K,
\]
be its normal cone, and let \(I_0^\alpha\) denote the Riemann--Liouville fractional integral
\[
(I_0^\alpha g)(t):=\frac1{\Gamma(\alpha)}\int_0^t(t-s)^{\alpha-1}g(s)\,ds .
\]
For an absolutely continuous \(u\) we write
\[
{}^C D_{0+}^{\alpha}u(t):=\frac1{\Gamma(1-\alpha)}\int_0^t(t-s)^{-\alpha}u'(s)\,ds
\quad (t>0).
\]

We study the fractional moving-convex-set sweeping inclusion
\[
{}^C D_{0+}^{\alpha}u(t)+N_{K(t)}(u(t))\ni f(t),\qquad 0<t\le T,\qquad u(0)=u_0\in K(0),
\tag{0.1}
\]
in the mild (Volterra) sense of the archived Part IV: \(u\in C([0,T];H)\) and there is a measurable selection \(\xi:(0,T)\to H\) with
\[
\xi(t)\in N_{K(t)}(u(t))\quad\text{a.e.},\qquad
u(t)=u_0+(I_0^\alpha(f-\xi))(t)\quad(0\le t\le T).
\tag{0.2}
\]
We also require \(\xi\in L^2(0,T;H)\) when discussing uniqueness; all explicit solutions below automatically satisfy this condition (indeed their selections are bounded on \((0,T]\)).

The moving-set problem with a general time-dependent \(K(t)\) was explicitly left open in Part IV of `friction_findings.tex` (§10, items 1 and 4) and again in §9(iii) of the accepted follow-up `smy54hzfw/m3`. Here we settle the following narrow, complete package.

* **Theorem A (uniqueness for arbitrary moving convex sets in the \(L^2\) class).** For every measurable family \(t\mapsto K(t)\) of nonempty closed convex subsets of \(H\), every \(f\in L^2(0,T;H)\) and every fixed \(u_0\in K(0)\), there is at most one \(L^2\)-mild solution of (0.1).
* **Theorem B (explicit existence for nested sets).** With \(f=0\), existence is proved, with an explicit Lipschitz solution and explicit normal-cone selection, for three nested moving families:
  1. moving intervals \([a(t),b(t)]\subset\mathbb R\);
  2. translated axis-aligned boxes \(c+\prod_{i=1}^d[-h_i(t),h_i(t)]\subset\mathbb R^d\);
  3. balls \(\overline B(c,R(t))\subset\mathbb R^d\) with shrinking radii.
  The solution is the projection/clamp of \(u_0\) onto \(K(t)\). Its selection obeys an explicit \(L^\infty\) bound
  \[
  |\xi(t)|\le L\,\frac{t^{1-\alpha}}{\Gamma(2-\alpha)}
  \le L\,\frac{T^{1-\alpha}}{\Gamma(2-\alpha)},
  \tag{0.3}
  \]
  where \(L\) is a Lipschitz constant for the moving boundary (or the Euclidean combination of coordinate constants for boxes).
* **Corollary C (nonzero forcing on a moving boundary arc).** Starting on a moving upper or lower endpoint of an interval, explicit nonzero forcing is admissible whenever the normal-cone sign condition holds; the solution follows that endpoint and is unique.

The result is deliberately narrow: it does not solve existence for arbitrary/non-nested \(K(t)\), nor for arbitrary forcing from an interior initial point. Those exclusions are listed in §7.

---

## 1. The fractional positivity lemma (archived input, short self-contained proof)

We use the following lemma, which is Lemma 1.1 of member `m2` of the archived swarm `smy3a7b4s` (Part IV of `friction_findings.tex`).

**Lemma 1 (strict positivity of the fractional integral form).** Let \(z\in L^2(0,T;\mathbb R^d)\), extended by \(0\) outside \((0,T)\). Then
\[
Q_\alpha(z):=\int_0^T\langle z(t),(I_0^\alpha z)(t)\rangle\,dt\ge 0,
\tag{1.1}
\]
with equality if and only if \(z=0\) a.e.

*Proof.* For a scalar component \(z\), symmetrizing the upper-triangular double integral gives, in the sense of the Fourier representation (equivalently by Plancherel after kernel convolution),
\[
Q_\alpha(z)=\frac{1}{2\Gamma(\alpha)}
\int_{\mathbb R^2}z(t)z(s)\,|t-s|^{\alpha-1}\,dt\,ds
=c_\alpha\int_{\mathbb R}|\tau|^{-\alpha}|\widehat z(\tau)|^2\,d\tau,
\tag{1.2}
\]
where \(c_\alpha>0\) comes from the one-dimensional Fourier transform of \(|x|^{\alpha-1}\) (with \(0<\alpha<1\)) and \(\widehat z\) is the \(L^2\) Fourier transform. The integral is finite because \(|\tau|^{-\alpha}\) is locally integrable at \(0\) and bounded on \(|\tau|\ge1\). Hence \(Q_\alpha(z)\ge0\), and \(Q_\alpha(z)=0\) forces \(|\widehat z(\tau)|^2|\tau|^{-\alpha}=0\) a.e., hence \(z=0\) in \(L^2\). Summing over finitely many components proves the vector case. \(\square\)

We stress that no monotonicity of the kernel is claimed; the positivity is the strict accretivity of \(I_0^\alpha\) in \(L^2\).

---

## 2. Theorem A: uniqueness for arbitrary moving convex sets

**Theorem A.** Let \(t\mapsto K(t)\subset H\) be any family of nonempty closed convex sets such that \(t\mapsto K(t)\) has a measurable graph/selection meaning sufficient for (0.2); let \(f\in L^2(0,T;H)\) and \(u_0\in K(0)\). Suppose \(u_1,u_2\in C([0,T];H)\) are two mild solutions with selections \(\xi_1,\xi_2\in L^2(0,T;H)\). Then \(u_1=u_2\) on \([0,T]\) and \(\xi_1=\xi_2\) a.e.

*Proof.* Put \(w:=u_1-u_2\) and \(z:=\xi_1-\xi_2\). Subtracting the two mild identities cancels \(f\) and \(u_0\):
\[
w(t)=-(I_0^\alpha z)(t),\qquad 0\le t\le T.
\tag{2.1}
\]
For a.e. \(t\), \(\xi_i(t)\in N_{K(t)}(u_i(t))\). The normal cone to a fixed convex set is monotone: if \(\xi_1\in N_K(u_1)\) and \(\xi_2\in N_K(u_2)\), then using the definition with \(v=u_2\) and \(v=u_1\) respectively,
\[
\langle \xi_1,u_2-u_1\rangle\le0,\qquad
\langle \xi_2,u_1-u_2\rangle\le0,
\]
so
\[
\langle \xi_1(t)-\xi_2(t),u_1(t)-u_2(t)\rangle\ge0
\quad\text{a.e.}
\tag{2.2}
\]
Since \(w\in C([0,T];H)\) is bounded on \((0,T)\) and \(z\in L^2\), the product \(\langle z,w\rangle\) is integrable. Integrating (2.2) and using (2.1),
\[
0\le\int_0^T\langle z(t),w(t)\rangle\,dt
=-\int_0^T\langle z(t),(I_0^\alpha z)(t)\rangle\,dt
=-Q_\alpha(z)\le0.
\tag{2.3}
\]
Thus \(Q_\alpha(z)=0\). Lemma 1 yields \(z=0\) a.e.; then (2.1) gives \(w\equiv0\) and \(u_1=u_2\). \(\square\)

**Remarks.**
1. No monotonicity of \(K(t)\) in time, no boundedness of \(K(t)\), and no compactness of \(K(t)\) is used in Theorem A: only the pointwise convexity at each fixed time \(t\).
2. The \(L^2\) hypothesis on the selections is used to invoke Lemma 1. In the explicit solutions below it holds with \(\xi\in L^\infty(0,T;H)\).

---

## 3. A one-dimensional nested-clamp sign lemma

The existence result is driven by the following elementary observation, which explains why nested intervals and boxes escape the normal-cone sign obstruction created by fractional memory.

**Lemma 2 (nested clamp).** Let \(0\le T\le\infty\). Let \(\varphi,\psi:[0,T]\to\mathbb R\) be Lipschitz, with \(\varphi\) nondecreasing, \(\psi\) nonincreasing, and \(\varphi(t)\le\psi(t)\) for all \(t\). Let \(u_0\in[\varphi(0),\psi(0)]\), and define
\[
w(t):=\min\{\max\{u_0,\varphi(t)\},\psi(t)\}
=\begin{cases}
\varphi(t),&u_0<\varphi(t),\\
u_0,&\varphi(t)\le u_0\le\psi(t),\\
\psi(t),&u_0>\psi(t).
\end{cases}
\tag{3.1}
\]
Then \(w\) is Lipschitz, and for every \(t>0\):

1. if \(\varphi(t)<w(t)<\psi(t)\), then \(w(s)=u_0\) for all \(s\in[0,t]\), hence \(w'=0\) a.e. on \((0,t)\) and \(({}^C D_{0+}^{\alpha}w)(t)=0\);
2. if \(w(t)=\varphi(t)<\psi(t)\), then \(w'(s)\ge0\) a.e. on \((0,t)\), and therefore
   \[
   ({}^C D_{0+}^{\alpha}w)(t)=\frac1{\Gamma(1-\alpha)}\int_0^t(t-s)^{-\alpha}w'(s)\,ds\ge0;
   \tag{3.2}
   \]
3. if \(w(t)=\psi(t)>\varphi(t)\), then \(w'(s)\le0\) a.e. on \((0,t)\), and therefore
   \[
   ({}^C D_{0+}^{\alpha}w)(t)\le0.
   \tag{3.3}
   \]
If \(\varphi(t)=\psi(t)\), then \(w(t)=\varphi(t)=\psi(t)\) and no sign restriction on the fractional derivative is needed.

*Proof.* The map (3.1) is a composition of Lipschitz functions, hence \(w\) is Lipschitz. Its a.e. derivative exists and is bounded.

1. If \(\varphi(t)<w(t)<\psi(t)\), then \(w(t)=u_0\). Since \(\varphi(s)\le\varphi(t)<u_0\) and \(\psi(s)\ge\psi(t)>u_0\) for \(0\le s\le t\), (3.1) gives \(w(s)=u_0\) on \([0,t]\), so \(w'=0\) a.e. there and the Caputo integral vanishes.

2. If \(w(t)=\varphi(t)<\psi(t)\), then \(u_0\le\varphi(t)\), and for \(0\le s<t\),
   \[
   \psi(s)\ge\psi(t)>\varphi(t)\ge u_0.
   \]
   Thus on \((0,t)\) the upper clamp never acts, and \(w(s)=\max\{u_0,\varphi(s)\}\). Since \(\varphi'\ge0\) a.e. (a nondecreasing Lipschitz function has a nonnegative a.e. derivative) and \(w'=0\) where \(\varphi<u_0\), we have \(w'=0\) or \(w'=\varphi'\ge0\) a.e. on \((0,t)\). Because the kernel \((t-s)^{-\alpha}\) is positive, the Caputo integral at \(t\) has nonnegative sign, proving (3.2).

3. If \(w(t)=\psi(t)>\varphi(t)\), then \(u_0\ge\psi(t)\), and for \(0\le s<t\),
   \[
   \varphi(s)\le\varphi(t)<\psi(t)\le u_0.
   \]
   Hence the lower clamp never acts, \(w(s)=\min\{u_0,\psi(s)\}\), and \(w'=0\) or \(w'=\psi'\le0\) a.e. on \((0,t)\); therefore \(({}^C D_{0+}^{\alpha}w)(t)\le0\). \(\square\)

---

## 4. Theorem B: explicit existence for three nested moving families with \(f=0\)

All three cases take \(f=0\). In each case, define
\[
\xi(t):=-\bigl({}^C D_{0+}^{\alpha}u\bigr)(t)\quad (t>0).
\tag{4.1}
\]
Since \(u\) is Lipschitz with derivative bounded by \(L\) a.e., its Caputo derivative exists for every \(t>0\) and satisfies
\[
|\xi(t)|\le \frac{L}{\Gamma(1-\alpha)}\int_0^t(t-s)^{-\alpha}\,ds
=\frac{L\,t^{1-\alpha}}{\Gamma(2-\alpha)}
\le\frac{L\,T^{1-\alpha}}{\Gamma(2-\alpha)}.
\tag{4.2}
\]
Here we used \((1-\alpha)\Gamma(1-\alpha)=\Gamma(2-\alpha)\). In particular \(\xi\in L^\infty(0,T;H)\subset L^2(0,T;H)\). Also, since \(u\in AC([0,T])\) and \(u(0)=u_0\),
\[
I_0^\alpha({}^C D_{0+}^{\alpha}u)=u-u_0,
\tag{4.3}
\]
so (4.1) immediately gives the mild identity \(u=u_0+I_0^\alpha(0-\xi)\). It remains only to check the pointwise normal-cone membership.

### 4.1 Nested moving intervals in \(\mathbb R\)

Let \(a,b:[0,T]\to\mathbb R\) be Lipschitz, with \(a\) nondecreasing, \(b\) nonincreasing, and \(a(t)\le b(t)\) for all \(t\). Let \(u_0\in[a(0),b(0)]\), put
\[
K(t):=[a(t),b(t)],\qquad u(t):=\min\{\max\{u_0,a(t)\},b(t)\}.
\tag{4.4}
\]
Then \(u(t)\in K(t)\). Since \(N_{K(t)}(a(t))=(-\infty,0]\) when \(a(t)<b(t)\), \(N_{K(t)}(b(t))=[0,\infty)\) when \(a(t)<b(t)\), \(N_{K(t)}(u)=\{0\}\) in the interior, and \(N_{\{c\}}(c)=\mathbb R\), Lemma 2 gives respectively:

* interior: \({}^C D^\alpha u=0\), hence \(\xi=0\in N_{K(t)}(u(t))\);
* lower endpoint \(u(t)=a(t)<b(t)\): \({}^C D^\alpha u(t)\ge0\), hence \(\xi(t)\le0\in N_{K(t)}(u(t))\);
* upper endpoint \(u(t)=b(t)>a(t)\): \({}^C D^\alpha u(t)\le0\), hence \(\xi(t)\ge0\in N_{K(t)}(u(t))\);
* collapsed interval \(a(t)=b(t)\): \(N_{\{a(t)\}}(a(t))=\mathbb R\), so any \(\xi(t)\) belongs.

Thus (0.1) holds a.e. with \(f=0\). If \(L=\max\{\operatorname{Lip}(a),\operatorname{Lip}(b)\}\), then (4.2) holds. Existence and uniqueness (Theorem A) are proved.

### 4.2 Translated nested axis-aligned boxes in \(\mathbb R^d\)

Let \(c\in\mathbb R^d\), and let \(h_i:[0,T]\to[0,\infty)\), \(i=1,\dots,d\), be nonincreasing Lipschitz functions. Set
\[
K(t):=c+\prod_{i=1}^d[-h_i(t),h_i(t)],
\qquad u_0\in K(0),
\tag{4.5}
\]
and, writing \(u_{0,i}-c_i\) for the initial local coordinate, define
\[
u_i(t):=c_i+\min\{\max\{u_{0,i}-c_i,-h_i(t)\},\,h_i(t)\},\qquad i=1,\dots,d.
\tag{4.6}
\]
For each coordinate \(i\), apply Lemma 2 with \(\varphi(t)=-h_i(t)\) (nondecreasing), \(\psi(t)=h_i(t)\) (nonincreasing), and initial local value \(u_{0,i}-c_i\). The product normal cone identity
\[
N_{K(t)}(u(t))=\prod_{i=1}^d N_{[-h_i(t),h_i(t)]}(u_i(t)-c_i)
\tag{4.7}
\]
is elementary (vary one coordinate while keeping the others fixed for the forward inclusion, and sum the resulting scalar inequalities for the converse). Coordinate by coordinate, Lemma 2 gives:

* if \(-h_i(t)<u_i-c_i<h_i(t)\), then \({}^C D^\alpha(u_i-c_i)(t)=0=\xi_i(t)\);
* if \(h_i(t)>0\) and \(u_i-c_i=h_i(t)\) (upper face), then \({}^C D^\alpha(u_i-c_i)(t)\le0\), so \(\xi_i(t)\ge0\in N_{[-h_i,h_i]}(h_i)\);
* if \(h_i(t)>0\) and \(u_i-c_i=-h_i(t)\) (lower face), then \({}^C D^\alpha(u_i-c_i)(t)\ge0\), so \(\xi_i(t)\le0\in N_{[-h_i,h_i]}(-h_i)\);
* if \(h_i(t)=0\), the coordinate interval is \(\{0\}\), whose normal cone is all of \(\mathbb R\); hence any sign of \(\xi_i\) is admissible.

Since the Caputo derivative of the constant \(c_i\) is zero, \(\xi_i=-{}^C D^\alpha u_i\) is exactly the coordinate selection. Thus \(\xi(t)\in N_{K(t)}(u(t))\) a.e., and \(u\) is an explicit mild solution. If \(L_i\) is a Lipschitz constant for \(h_i\), then
\[
|\xi_i(t)|\le L_i\,\frac{t^{1-\alpha}}{\Gamma(2-\alpha)}
\quad\text{and}\quad
|\xi(t)|_2\le\Bigl(\sum_{i=1}^dL_i^2\Bigr)^{1/2}\frac{t^{1-\alpha}}{\Gamma(2-\alpha)},
\tag{4.8}
\]
which is (0.3) with \(L=(\sum_iL_i^2)^{1/2}\). A constant orthogonal rotation of the whole box may also be inserted without changing the argument. Uniqueness follows from Theorem A.

### 4.3 Shrinking balls in \(\mathbb R^d\)

Let \(c\in\mathbb R^d\), and let \(R:[0,T]\to[0,\infty)\) be nonincreasing and \(L_R\)-Lipschitz. Let
\[
K(t):=\overline B(c,R(t)),\qquad u_0\in K(0),\qquad
\rho_0:=|u_0-c|.
\tag{4.9}
\]
If \(\rho_0>0\), put \(e:=(u_0-c)/\rho_0\) and
\[
\rho(t):=\min\{\rho_0,R(t)\},\qquad u(t):=c+\rho(t)e.
\tag{4.10}
\]
If \(\rho_0=0\), simply put \(u(t)\equiv c\) (then \(\rho(t)\equiv0\), \(e\) need not be chosen). Formula (4.10) is the radial clamp (3.1) with \(\varphi\equiv0\), \(\psi=R\), and initial value \(\rho_0\ge0\). Therefore:

* if \(0<\rho(t)<R(t)\), then \(\rho'(s)=0\) on \((0,t)\) and \({}^C D^\alpha\rho(t)=0\), so \(\xi(t)=0\), which is the normal cone at an interior point;
* if \(0<\rho(t)=R(t)\), then \({}^C D^\alpha\rho(t)\le0\), so \(\xi(t)=\lambda(t)e\) with \(\lambda(t)=-{}^C D^\alpha\rho(t)\ge0\), which is exactly the outward normal cone \(N_{\overline B(c,R(t))}(c+R(t)e)=\{\lambda e:\lambda\ge0\}\);
* if \(R(t)=0\), then \(u(t)=c\), and \(N_{\{c\}}(c)=\mathbb R^d\), so any \(\xi(t)\) is admissible;
* if \(\rho_0=0\) and \(R(t)>0\), then \(u(t)=c\) is interior and \(\xi=0\); if also \(R(t)=0\), the normal cone is all of \(\mathbb R^d\) and \(\xi=0\) is still admissible.

Thus \(u\) is an explicit mild solution with \(f=0\), and (4.2) holds with \(L=L_R\). Again Theorem A gives uniqueness.

### 4.4 Summary theorem

Combining §§4.1--4.3:

**Theorem B.** Under the hypotheses of any of §§4.1, 4.2 or 4.3, the function \(u\) defined there is the unique \(L^2\)-mild solution of (0.1) with \(f=0\), it is Lipschitz and hence absolutely continuous, the classical relation \({}^C D_{0+}^{\alpha}u+\xi=0\) holds a.e. with \(\xi=-{}^C D_{0+}^{\alpha}u\in N_{K(t)}(u(t))\), and the explicit bounds (4.2)/(4.8) hold.

---

## 5. Corollary C: nonzero forcing on a moving boundary arc

The uniqueness theorem also permits nonzero forcing whenever an explicit boundary arc is a known solution.

**Corollary C.** Let \(0<\alpha<1\), \(T>0\), and let \(a,b:[0,T]\to\mathbb R\) be Lipschitz with \(a\) nondecreasing, \(b\) nonincreasing, \(a\le b\). Let \(K(t)=[a(t),b(t)]\).

1. Suppose \(u_0=b(0)\) and \(f\in L^2(0,T)\) satisfies
   \[
   f(t)\ge ({}^C D_{0+}^{\alpha}b)(t)\quad\text{a.e. on }(0,T).
   \tag{5.1}
   \]
   Then \(u(t):=b(t)\) is the unique \(L^2\)-mild solution of (0.1), with selection
   \[
   \xi(t):=f(t)-({}^C D_{0+}^{\alpha}b)(t)\ge0.
   \tag{5.2}
   \]
2. Suppose \(u_0=a(0)\) and \(f\in L^2(0,T)\) satisfies
   \[
   f(t)\le ({}^C D_{0+}^{\alpha}a)(t)\quad\text{a.e. on }(0,T).
   \tag{5.3}
   \]
   Then \(u(t):=a(t)\) is the unique \(L^2\)-mild solution, with
   \[
   \xi(t):=f(t)-({}^C D_{0+}^{\alpha}a)(t)\le0.
   \tag{5.4}
   \]

*Proof.* Consider case 1. Since \(b\) is Lipschitz, \(b'\) is bounded, so \({}^C D_{0+}^{\alpha}b\in L^\infty(0,T)\); hence \(\xi\in L^2\). At every \(t\) with \(a(t)<b(t)\), \(\xi(t)\ge0\in N_{[a(t),b(t)]}(b(t))=[0,\infty)\); if \(a(t)=b(t)\), the normal cone is \(\mathbb R\), so \(\xi(t)\) is still admissible. Also, because \(b\in AC\) and \(b(0)=u_0\), the semigroup identity (4.3) gives \(I_0^\alpha({}^C D_{0+}^{\alpha}b)=b-b(0)\). Therefore
\[
u_0+I_0^\alpha(f-\xi)
=b(0)+I_0^\alpha({}^C D_{0+}^{\alpha}b)=b.
\]
Thus \(u=b\) is a mild solution; Theorem A makes it unique. Case 2 is identical with sign reversed. \(\square\)

**Example (explicit nonzero forcing).** Take \(b(t)=b_0-ct\) with \(c>0\). Then
\[
({}^C D_{0+}^{\alpha}b)(t)=-\,c\,\frac{t^{1-\alpha}}{\Gamma(2-\alpha)}\le0.
\]
Consequently **any** \(f\ge0\), in particular any constant positive forcing \(f\equiv f_0>0\), satisfies (5.1), and the solution starting at the upper endpoint is \(u(t)=b_0-ct\), with normal reaction \(\xi(t)=f_0+c\,t^{1-\alpha}/\Gamma(2-\alpha)\ge0\). Thus nonzero forcing is not an obstruction on a boundary arc.

---

## 6. Why the nested direction works, and exact constants

The mechanism is visible in Lemma 2. For a nested interval or box, once a coordinate leaves the initial point it can move in only one direction: the lower boundary moves upward, so \(w'\ge0\), or the upper boundary moves downward, so \(w'\le0\). The Caputo operator is a positive-weight average of **all past derivatives**,
\[
({}^C D_{0+}^{\alpha}w)(t)=\frac1{\Gamma(1-\alpha)}\int_0^t(t-s)^{-\alpha}w'(s)\,ds,
\]
so the sign of every past derivative is inherited by the fractional derivative. This sign is precisely the sign required by the normal cone at the corresponding boundary. For a general moving convex set the direction of motion can rotate, and past derivative vectors need not lie in the normal cone at the current point; that is the main obstruction left outside this theorem.

The constants are explicit:
\[
C_{\alpha,T,L}:=\frac{L\,T^{1-\alpha}}{\Gamma(2-\alpha)},
\qquad |\xi(t)|\le C_{\alpha,T,L}\quad(0<t\le T),
\tag{6.1}
\]
with \(L=\max(\operatorname{Lip}(a),\operatorname{Lip}(b))\) in §4.1, \(L=(\sum_i L_i^2)^{1/2}\) in §4.2, and \(L=L_R\) in §4.3. The sharper pointwise bound uses \(t^{1-\alpha}\) in place of \(T^{1-\alpha}\). No smallness assumption on \(T\) or on the boundary speed is required: the Lipschitz clamp is globally defined whenever the nested sets remain valid.

---

## 7. What is archived/classical, what is new, and what is not claimed

### 7.1 Classical and archived inputs

* Classical subdifferential normal-cone calculus and maximal monotonicity: for a fixed closed convex set, \(N_K\) is a maximal monotone graph and satisfies the pointwise inequality (2.2). Classical references include Brézis's monograph and Moreau's sweeping-process papers.
* Classical fractional calculus facts: definition of \(I_0^\alpha\) and \({}^C D_{0+}^{\alpha}\), semigroup law \(I_0^\alpha{}^C D_{0+}^{\alpha}u=u-u_0\), and differentiation under the integral for Lipschitz functions (Samko--Kilbas--Marichev; Podlubny).
* Archived input, not reproved as new: Definition 0.1 of a mild solution and Lemma 1.1 (our Lemma 1) from member `m2` of swarm `smy3a7b4s`, published in Part IV of `results/friction_findings.tex`. A short proof of Lemma 1 is included for readability. The bounded-potential existence theory and the scalar exact Coulomb/power profiles from that report are used only as background, not re-proved here.
* The open status of the moving-set problem is recorded in §10 of Part IV of `friction_findings.tex` and in §9(iii) of `results/friction_findings_ii/swarm_smy54hzfw_m3/report.md`.

### 7.2 Proved in this report

* Theorem A: uniqueness of \(L^2\)-mild solutions for **arbitrary** measurable moving convex sets \(K(t)\), with \(L^2\) forcing and fixed initial datum.
* Lemma 2: the nested-clamp sign lemma.
* Theorem B: explicit existence (and, with Theorem A, uniqueness) for nested moving intervals, translated axis-aligned boxes, and shrinking balls with \(f=0\), including the explicit selection \(\xi=-{}^C D_{0+}^{\alpha}u\), Lipschitz regularity, and constants (4.2), (4.8), (6.1).
* Corollary C: explicit existence and uniqueness for nonzero forcing on a moving upper or lower boundary arc of an interval, with the sign conditions (5.1)/(5.3); the constant-forcing example in §5.

### 7.3 Explicitly not claimed

* Existence for a general (non-nested or otherwise non-clamp) moving convex set \(K(t)\). Theorem A gives uniqueness there, not existence.
* Uniqueness outside the class of selections \(\xi\in L^2(0,T;H)\); a selection in \(L^1\) or a measure setting is not treated.
* Interior-start existence with nonzero forcing for moving sets.
* Time-dependent potentials beyond normal cones of nested sets, moving obstacles in higher-dimensional general geometry, or orders \(\alpha\ge1\).
* General Sonine kernels replacing \(I_0^\alpha\); that is a separate Sonine-kernel question.
* Any priority claim in the literature.

---

## 8. Deterministic verification

The file `verify.py` (output saved in `verify_output.txt`, ending in `ALL CHECKS PASSED`) checks the algebraic identities and the constructed solutions on fixed grids:

* **C1:** the polynomial/Beta evaluation of \(Q_\alpha(z)\) for constant, linear, sign-changing linear and sign-changing quadratic \(z\), at \(\alpha\in\{0.2,0.5,0.8\}\), verifying strict positivity; and the exact identity \(Q_\alpha(1)=T^{\alpha+1}/\Gamma(\alpha+2)\).
* **C2:** three exact interval-clamp scenarios (lower hit, upper hit, permanently interior) at six times per \(\alpha\), checking membership in \([a(t),b(t)]\), the normal-cone sign, the exact mild identity, and the pointwise bound \(|\xi(t)|\le Lt^{1-\alpha}/\Gamma(2-\alpha)\).
* **C3:** a translated three-dimensional nested box with a `+`-face hit, a `-`-face hit and an interior coordinate, checking coordinatewise normal-cone signs, the component mild identities and the Euclidean bound (4.8).
* **C4:** a shrinking ball in \(\mathbb R^3\) with radial initial datum, checking radial normal alignment, boundary/interior cases, vector mild residual and (4.2).
* **C5:** the forced moving upper-boundary arc with constant positive forcing, checking \(\xi\ge0\) and the exact mild identity.
* **C6:** \(\Gamma(2-\alpha)=(1-\alpha)\Gamma(1-\alpha)\) and sample normal-cone monotonicity on an interval.

These checks are numerical consistency checks of explicit formulas; the proofs in §§1--5 are independent of them.
