# Nilpotent degree-$+1$ graded derivations of the de Rham algebra are Lie-algebroid differentials on $TM$

**Member:** `m7` — **swarm:** `smy53zv3c` — **direction:** `d4` (Part I, open point 3).

**Status.** Complete, self-contained proof of one classification theorem with explicit formulas, coordinate criteria, sharp corollaries, and deterministic verification in `verify.py` (output in `verify_output.txt`, ending in `ALL CHECKS PASSED`). No claim of literature priority is made; see `sources.md` for the separation between classical, archived and new material.

---

## 0. Result

Let $M$ be a connected smooth manifold without boundary (a closed manifold is a special case), and let $\Omega^\bullet(M)$ be the graded algebra of smooth real differential forms. A **degree-$+1$ graded derivation** is a family of $\mathbb R$-linear maps $D_k:\Omega^k(M)\to\Omega^{k+1}(M)$ such that
\[
D(\alpha\wedge\beta)=D\alpha\wedge\beta+(-1)^p\alpha\wedge D\beta
\qquad(\alpha\in\Omega^p(M),\ \beta\in\Omega^\bullet(M)).
\tag{0.1}
\]
We say $D$ is **nilpotent** if $D^2=0$ on all forms.

### Theorem A (classification)

There is a canonical bijection
\[
\left\{\begin{array}{c}
\text{nilpotent degree-$+1$ graded derivations }D\text{ of }\Omega^\bullet(M)
\end{array}\right\}
\;\longleftrightarrow\;
\left\{\begin{array}{c}
\text{Lie-algebroid structures }(\rho,[\,\cdot\,,\cdot\,])
\text{ on the tangent bundle }TM
\end{array}\right\},
\tag{0.2}
\]
where a Lie-algebroid structure on $TM$ means a smooth bundle map $\rho:TM\to TM$ (the anchor) and an $\mathbb R$-bilinear skew bracket on $\Gamma(TM)$ satisfying, for all $X,Y\in\Gamma(TM)$ and $f\in C^\infty(M)$,
\[
[X,fY]=f[X,Y]+\rho(X)(f)\,Y,
\tag{L1}
\]
\[
[\rho X,\rho Y]_{\mathrm{Lie}}=\rho([X,Y]),
\tag{L2}
\]
\[
[X,[Y,Z]]+[Y,[Z,X]]+[Z,[X,Y]]=0.
\tag{L3}
\]
Here $[\,\cdot\,,\cdot\,]_{\mathrm{Lie}}$ denotes the ordinary Lie bracket of vector fields.

The bijection is explicit. Given $D$:

1. There is a unique smooth bundle map $A:T^*M\to T^*M$ such that
   \[
   Df=A(df)\qquad(f\in C^\infty(M)).
   \tag{0.3}
   \]
   Define $\rho:TM\to TM$ by
   \[
   df(\rho X)=(Df)(X)\qquad(f\in C^\infty(M),\ X\in\Gamma(TM)),
   \tag{0.4}
   \]
   i.e. $\rho$ is the transpose of $A$.
2. Define a skew bracket on $\Gamma(TM)$ by
   \[
   \alpha([X,Y])
   =\rho X\bigl(\alpha(Y)\bigr)-\rho Y\bigl(\alpha(X)\bigr)-(D\alpha)(X,Y)
   \qquad(\alpha\in\Omega^1(M)).
   \tag{0.5}
   \]
   Then $(\rho,[\,\cdot\,,\cdot\,])$ satisfies (L1)–(L3). Conversely, $D$ is recovered from $(\rho,[\,\cdot\,,\cdot\,])$ by the Chevalley–Eilenberg formula
   \[
   \begin{aligned}
   (D\alpha)(X_0,\dots,X_p)
   &=\sum_{r=0}^{p}(-1)^r(\rho X_r)
     \Bigl(\alpha(X_0,\dots,\widehat{X_r},\dots,X_p)\Bigr)\\
   &\quad+\sum_{0\le r<s\le p}(-1)^{r+s}
     \alpha\Bigl([X_r,X_s],X_0,\dots,\widehat{X_r},\dots,\widehat{X_s},\dots,X_p\Bigr),
   \end{aligned}
   \tag{0.6}
   \]
   with $Df=\rho^*df$ for $p=0$ and $D\alpha(X,Y)=\rho X(\alpha(Y))-\rho Y(\alpha(X))-\alpha([X,Y])$ for $p=1$.

Equivalently, for a fixed smooth bundle map $A:T^*M\to T^*M$ with transpose $\rho=A^*$, nilpotent derivations $D$ satisfying $Df=A(df)$ are in bijection with brackets on $\Gamma(TM)$ such that $(\rho,[\,\cdot\,,\cdot\,])$ satisfies (L1)–(L3). This is a complete answer to Part I open point 3 of the archived volume, where the case $A=\mathrm{Id}$ was proved rigid in Theorem 2.1(2) and the general $A$ was left aside.

### Main corollaries (proved in §4)

* **(Rigidity at $D_0=d$.)** If $D$ is nilpotent and $Df=df$ for every $f$, then $D=d$ on all forms. This recovers archived Theorem 2.1(2).
* **(Vanishing on functions $A=0$.)** If $Df=0$ for every $f$, then $D$ is $C^\infty(M)$-linear and is exactly the Chevalley–Eilenberg operator of a smooth family of Lie-algebra brackets on the tangent spaces $T_xM$:
  \[
  (D\alpha)(X,Y)=-\alpha([X,Y]),\qquad [X,fY]=f[X,Y].
  \]
  Nonzero examples exist in every dimension $n\ge2$.
* **(Invertible $A$.)** For every smooth bundle isomorphism $A:T^*M\to T^*M$ there is exactly one nilpotent degree-$+1$ graded derivation $D$ with $Df=A(df)$. Its bracket is
  \[
  [X,Y]_\rho=\rho^{-1}\bigl([\rho X,\rho Y]_{\mathrm{Lie}}\bigr),
  \qquad \rho=A^*.
  \tag{0.7}
  \]
* **(Scalar $A$.)** For every $g\in C^\infty(M)$ the operator
  \[
  D_g\alpha=g\,d\alpha-p\,dg\wedge\alpha\qquad(\alpha\in\Omega^p(M))
  \tag{0.8}
  \]
  is a nilpotent degree-$+1$ graded derivation with $D_0f=g\,df$ (so $A=g\,\mathrm{Id}$), and it is the unique one with this $A$ whenever $g$ is nowhere zero.
* **(One dimension.)** On a connected $1$-manifold every nilpotent degree-$+1$ graded derivation is
  \[
  D_a f=a(x)f'(x)\,dx,\qquad D_a(\Omega^1)=0,
  \tag{0.9}
  \]
  for an arbitrary smooth function $a$.
* **(Obstruction on $A$.)** In every nilpotent derivation the distribution $\operatorname{im}\rho$ is involutive: $[\rho X,\rho Y]_{\mathrm{Lie}}\in\operatorname{im}\rho$. It need not have constant rank; where its rank is constant, Frobenius gives a foliation tangent to $\operatorname{im}\rho$. Not every bundle map $A$ is admissible; an explicit non-integrable example is in §4.6.
* **(Constant matrices on tori.)** On $\mathbb T^n$ with standard coordinates, every constant matrix $M\in\mathrm{Mat}_n(\mathbb R)$ gives a nilpotent derivation by $D_Mf=M(df)$, $D_M(dx^i)=0$, extended by graded Leibniz; $D_M=d$ iff $M=\mathrm{Id}$. For invertible $M$ this is the unique derivation with $D_0f=M(df)$.

---

## 1. Setting and archived input

All manifolds are smooth, connected, without boundary unless stated, and all forms are smooth. No metric, orientation or Hodge star enters the classification.

The archived Part I (Theorem 2.1(1), equation (2.2)) proves the following fact, which we use and reprove for completeness.

**Lemma 1.1 (Archived Theorem 2.1(1)).** Let $D$ be a degree-$+1$ graded derivation of $\Omega^\bullet(M)$. Then $D(1)=0$, and there is a unique smooth bundle map $A:T^*M\to T^*M$ such that $Df=A(df)$ for every $f\in C^\infty(M)$. In particular $D|_{C^\infty(M)}$ is local and of order at most one.

**Proof.** Putting $f=g=1$ in $D(fg)=D(f)g+fD(g)$ gives $D(1)=2D(1)$, so $D(1)=0$. Fix $p\in M$ and a coordinate chart $(x^1,\dots,x^n)$ centred at $p$. Taylor's formula gives smooth functions $h_{ij}$ with
\[
f(x)=f(p)+\sum_i x^i\partial_i f(p)+\sum_{i,j}x^ix^jh_{ij}(x).
\]
Applying the Leibniz rule to the constant and linear terms, and using $D(x^ix^j)(p)=x^i(p)D(x^j)(p)+x^j(p)D(x^i)(p)=0$, gives
\[
(Df)(p)=\sum_i\partial_i f(p)\,D(x^i)(p).
\]
Thus $Df(p)$ depends only on $df_p$ and linearly on it. Defining $A_p(df_p):=(Df)(p)$ yields a well-defined fibre-linear map $A_p:T_p^*M\to T_p^*M$; coordinate invariance makes $A$ smooth. Uniqueness follows since $df_p$ ranges over all of $T_p^*M$. $\square$

We write
\[
\langle\alpha,\rho X\rangle:=\alpha(\rho X):=df(\rho X)=(Df)(X),
\qquad \alpha=df,\quad X\in\Gamma(TM),
\tag{1.1}
\]
which is well-defined because $df$ spans $T^*M$ pointwise; this is the transpose of $A$.

---

## 2. Algebraic identities for a derivation

Let $D$ be a degree-$+1$ graded derivation with associated $A$ and $\rho$ as in §1. Define the bracket by (0.5).

### Lemma 2.1 (Leibniz rule and skew-symmetry)

The formula (0.5) defines a smooth skew-symmetric bracket on $\Gamma(TM)$ satisfying (L1) and
\[
[fX,Y]=f[X,Y]-\rho(Y)(f)\,X,\qquad f\in C^\infty(M).
\tag{2.1}
\]

**Proof.** For fixed $X,Y$ and every $\alpha\in\Omega^1(M)$, the right-hand side of (0.5) is $C^\infty(M)$-linear in $\alpha$ (the derivative terms in $D\alpha$ are linear over functions), so it defines a smooth vector field $[X,Y]$. It is $\mathbb R$-linear and skew in $X,Y$ because $\alpha([Y,X])=-\alpha([X,Y])$. Replace $Y$ by $fY$ in (0.5):
\[
\begin{aligned}
\alpha([X,fY])
&=\rho X\bigl(f\alpha(Y)\bigr)-\rho(fY)\bigl(\alpha(X)\bigr)
  -(D\alpha)(X,fY)\\
&=\rho X(f)\alpha(Y)+f\rho X(\alpha(Y))
  -f\rho Y(\alpha(X))-f(D\alpha)(X,Y)\\
&=f\alpha([X,Y])+\rho X(f)\alpha(Y).
\end{aligned}
\]
Since $\alpha$ is arbitrary, $[X,fY]=f[X,Y]+\rho X(f)Y$, which is (L1). Applying skew-symmetry gives (2.1). $\square$

### Lemma 2.2 (Formula for $D$ on $2$-forms)

For every $2$-form $\beta$ and every $X,Y,Z\in\Gamma(TM)$,
\[
\begin{aligned}
(D\beta)(X,Y,Z)
&=\rho X\bigl(\beta(Y,Z)\bigr)-\rho Y\bigl(\beta(X,Z)\bigr)
  +\rho Z\bigl(\beta(X,Y)\bigr)\\
&\quad-\beta([X,Y],Z)+\beta([X,Z],Y)-\beta([Y,Z],X).
\end{aligned}
\tag{2.2}
\]

**Proof.** Both sides are $\mathbb R$-linear and local in $\beta$; it suffices to check $\beta=\alpha\wedge\gamma$ for $1$-forms $\alpha,\gamma$. This is a direct expansion using
\[
(D\alpha)(X,Y)=\rho X(\alpha(Y))-\rho Y(\alpha(X))-\alpha([X,Y])
\tag{2.3}
\]
and $D(\alpha\wedge\gamma)=D\alpha\wedge\gamma-\alpha\wedge D\gamma$. Alternatively, (2.2) is the $p=2$ case of the Chevalley–Eilenberg formula (0.6), which is verified below to be a graded derivation with the same values on $\Omega^0$ and $\Omega^1$. $\square$

### Lemma 2.3 (Square of $D$ on functions and $1$-forms)

Let $D$ be as above and let $[\,\cdot\,,\cdot\,]$ be the bracket (0.5).

1. For all $f\in C^\infty(M)$ and $X,Y\in\Gamma(TM)$,
   \[
   (D^2f)(X,Y)=df\bigl([\rho X,\rho Y]_{\mathrm{Lie}}-\rho([X,Y])\bigr).
   \tag{2.4}
   \]
   Hence $D^2f=0$ for all $f$ if and only if (L2) holds.
2. Assume (L2) holds. For every $\alpha\in\Omega^1(M)$ and $X,Y,Z\in\Gamma(TM)$,
   \[
   (D^2\alpha)(X,Y,Z)=\alpha\bigl([X,[Y,Z]]+[Y,[Z,X]]+[Z,[X,Y]]\bigr).
   \tag{2.5}
   \]
   Hence, under (L2), $D^2\alpha=0$ for all $\alpha\in\Omega^1(M)$ if and only if (L3) holds.

**Proof.** (1) Since $Df=\rho^*df$, we have $(Df)(Y)=df(\rho Y)$. Applying (2.3) to $Df$:
\[
(D^2f)(X,Y)
=\rho X\bigl(df(\rho Y)\bigr)-\rho Y\bigl(df(\rho X)\bigr)-df(\rho[X,Y]).
\]
The first two terms equal $[\rho X,\rho Y]_{\mathrm{Lie}}(f)=df([\rho X,\rho Y]_{\mathrm{Lie}})$, so subtracting $df(\rho[X,Y])$ gives (2.4). Thus $D^2f=0$ for all $f$ iff $df([\rho X,\rho Y]-\rho[X,Y])=0$ for all $f$, i.e. (L2).

(2) Write $\beta=D\alpha$. By (2.2),
\[
\begin{aligned}
(D^2\alpha)(X,Y,Z)
&=\rho X\beta(Y,Z)-\rho Y\beta(X,Z)+\rho Z\beta(X,Y)\\
&\quad-\beta([X,Y],Z)+\beta([X,Z],Y)-\beta([Y,Z],X).
\end{aligned}
\]
Substituting $\beta(U,V)=\rho U(\alpha(V))-\rho V(\alpha(U))-\alpha([U,V])$ and using (L2), the mixed terms group as
\[
\rho X\rho Y(\alpha(Z))-\rho Y\rho X(\alpha(Z))=\rho[X,Y](\alpha(Z))
\]
(and the analogous terms with $X\leftrightarrow Z$, $Y\leftrightarrow Z$), which cancel all terms of the form $\rho U(\alpha([V,W]))$ coming from the last three summands. What remains is
\[
(D^2\alpha)(X,Y,Z)
=\alpha\bigl([[X,Y],Z]-[[X,Z],Y]+[[Y,Z],X]\bigr),
\]
which is (2.5) because $[[X,Z],Y]=-[[Z,X],Y]$. $\square$

**Lemma 2.4 (Checking $D^2=0$ on functions and a local frame suffices).** If $D$ is a degree-$+1$ graded derivation, then $D^2$ is a degree-$+2$ graded derivation: for homogeneous $\alpha,\beta$,
\[
D^2(\alpha\wedge\beta)=D^2\alpha\wedge\beta+\alpha\wedge D^2\beta.
\tag{2.6}
\]
If $D^2f=0$ for all $f\in C^\infty(M)$ and $D^2(dx^i)=0$ for a local coordinate frame, then $D^2=0$ on all smooth forms.

**Proof.** (2.6) follows by opening $D(D\alpha\wedge\beta+(-1)^p\alpha\wedge D\beta)$. In a chart, any form is a sum of terms $f\,dx^{i_1}\wedge\cdots\wedge dx^{i_k}$; by (2.6), $D^2(f\,dx^{i_1}\wedge\cdots\wedge dx^{i_k})=D^2f\wedge dx^{i_1}\wedge\cdots\wedge dx^{i_k}+fD^2(dx^{i_1}\wedge\cdots\wedge dx^{i_k})$ (because $D^2$ is even). The first term vanishes, and the second expands by (2.6) into terms containing $D^2(dx^{i_r})=0$. $\square$

---

## 3. Proof of Theorem A

### 3.1 From a nilpotent derivation to a Lie-algebroid structure

Let $D$ be nilpotent. By Lemma 1.1, $Df=A(df)$ for a unique $A:T^*M\to T^*M$; define $\rho=A^*$ by (1.1), and define the bracket by (0.5). Lemma 2.1 gives bilinearity, skew-symmetry and (L1). Lemma 2.3(1) with $D^2f=0$ gives (L2). Lemma 2.3(2) with $D^2\alpha=0$ gives (L3). Thus $(\rho,[\,\cdot\,,\cdot\,])$ is a Lie-algebroid structure on $TM$.

Moreover $D$ equals the Chevalley–Eilenberg operator (0.6). Indeed both agree on functions by (1.1) and on $1$-forms by (0.5). Both are degree-$+1$ graded derivations: $D$ by hypothesis, and the operator (0.6) by the standard lemma proved next. Two degree-$+1$ graded derivations agreeing on $C^\infty(M)$ and on all $1$-forms agree on all forms: in a local chart, any form is generated by functions and the coordinate $1$-forms under wedge products, and the graded Leibniz rule determines the derivation on such products. Hence $D$ is given by (0.6).

### 3.2 From a Lie-algebroid structure to a nilpotent derivation

Conversely, let $(\rho,[\,\cdot\,,\cdot\,])$ satisfy (L1)–(L3). Define $D$ on functions by $Df=\rho^*df$, on $1$-forms by (2.3), and on all forms by (0.6).

**Lemma 3.1.** The formula (0.6) defines a degree-$+1$ graded derivation of $\Omega^\bullet(M)$.

**Proof.** The formula is coordinate-free and $\mathbb R$-multilinear; for $p=0$ it gives $(Df)(X)=\rho X(f)=\rho^*df(X)$, and for $p=1$ it gives (2.3). For $f\in C^\infty(M)$ and $\alpha\in\Omega^p$, expanding $(D(f\alpha))(X_0,\dots,X_p)$ by (0.6) and applying ordinary Leibniz to $(\rho X_r)(f\,\alpha(\cdots))$ gives $D(f\alpha)=Df\wedge\alpha+fD\alpha$. For a $1$-form $\eta$ and $\alpha\in\Omega^p$, expanding $(D(\eta\wedge\alpha))(X_0,\dots,X_{p+1})$ by (0.6), grouping the terms according to the $p+1$ cyclic orderings of the vector fields, and using (L1) to combine the bracket and anchor terms gives $D(\eta\wedge\alpha)=D\eta\wedge\alpha-\eta\wedge D\alpha$; this is exactly the graded Leibniz rule for a degree-$1$ factor (and for $p=1$ it is recorded explicitly in (2.2)). Since every form is locally a finite sum $f\,dx^{i_1}\wedge\cdots\wedge dx^{i_p}$ and each $dx^{i_r}$ is a $1$-form, iteration yields the full graded Leibniz rule $D(\alpha\wedge\beta)=D\alpha\wedge\beta+(-1)^p\alpha\wedge D\beta$. $\square$

For completeness, in a local chart the component formula for a $1$-form $\alpha=\sum_j\alpha_j\,dx^j$ is
\[
(D\alpha)_{ij}
=\sum_k\rho^k{}_i\,\partial_k\alpha_j
-\sum_k\rho^k{}_j\,\partial_k\alpha_i
-\sum_k c^k{}_{ij}\,\alpha_k,
\tag{3.1}
\]
where $\rho(\partial_i)=\sum_k\rho^k{}_i\partial_k$ and $[\partial_i,\partial_j]=\sum_k c^k{}_{ij}\partial_k$. Formula (0.6) gives on coordinate $1$-forms
\[
D(dx^k)=-\sum_{i<j}c^k{}_{ij}\,dx^i\wedge dx^j,
\tag{3.2}
\]
and on general forms it is the unique graded-derivation extension of these values.

Now compute the square. By (L2) and Lemma 2.3(1), $D^2f=0$ for all functions. By (L3) and Lemma 2.3(2), $D^2\alpha=0$ for all $1$-forms. In a local coordinate frame, (3.2) gives $D^2(dx^k)=0$ because $D(dx^k)$ is a $2$-form and (2.2) applied to the $1$-form $dx^k$ gives
\[
(D^2 dx^k)(\partial_i,\partial_j,\partial_\ell)
=dx^k\bigl(J(\partial_i,\partial_j,\partial_\ell)\bigr)=0
\]
by (L3). Hence Lemma 2.4 gives $D^2=0$ on all forms.

Finally, the two constructions are inverse: from $D$ we recover $A$ by Lemma 1.1 and the bracket by (0.5); from $(\rho,[\,,\,])$ the formulas for $D$ on functions and $1$-forms recover $\rho$ and (0.5). This proves Theorem A.

---

## 4. Coordinate criteria, corollaries and examples

### 4.1 Explicit coordinate form of the classification

In a local coordinate chart $(x^1,\dots,x^n)$, put
\[
\rho(\partial_i)=\sum_k\rho^k{}_i\,\partial_k,\qquad
[\partial_i,\partial_j]=\sum_kc^k{}_{ij}\,\partial_k,
\qquad c^k{}_{ji}=-c^k{}_{ij}.
\tag{4.1}
\]
Then $A(dx^k)=\sum_i\rho^k{}_i\,dx^i$, and a degree-$+1$ graded derivation with this $A$ is uniquely determined by the $2$-forms $D(dx^k)$, whose components are
\[
c^k{}_{ij}=-(D(dx^k))(\partial_i,\partial_j).
\tag{4.2}
\]
The nilpotence equations $D^2=0$ are exactly the following first-order and algebraic system:
\[
\sum_m\rho^m{}_i\,\partial_m\rho^k{}_j
-\sum_m\rho^m{}_j\,\partial_m\rho^k{}_i
=\sum_m c^m{}_{ij}\,\rho^k{}_m
\qquad\text{(anchor, from $D^2f=0$)}
\tag{4.3}
\]
and
\[
\sum_m\Bigl(
c^m{}_{ij}c^k{}_{m\ell}
+c^m{}_{j\ell}c^k{}_{mi}
+c^m{}_{\ell i}c^k{}_{mj}
\Bigr)=0
\qquad\text{(Jacobi, from $D^2\alpha=0$)}.
\tag{4.4}
\]
Indeed, a direct computation from (3.1) gives
\[
(D^2f)_{ij}
=\sum_k\Bigl(
\sum_m\rho^m{}_i\partial_m\rho^k{}_j
-\sum_m\rho^m{}_j\partial_m\rho^k{}_i
-\sum_m c^m{}_{ij}\rho^k{}_m
\Bigr)\partial_k f,
\tag{4.5}
\]
and, under (4.3),
\[
(D^2\alpha)_{ijk}
=\sum_m J^m{}_{ijk}\,\alpha_m,
\tag{4.6}
\]
where $J^m{}_{ijk}=\sum_\ell(c^\ell{}_{ij}c^m{}_{\ell k}+c^\ell{}_{jk}c^m{}_{\ell i}+c^\ell{}_{ki}c^m{}_{\ell j})$ is the Jacobiator. These formulas give a fully explicit finite system for any prescribed bundle map $A$ (i.e. prescribed $\rho$).

### 4.2 Rigidity when $D_0=d$

If $Df=df$ for all $f$, then $A=\mathrm{Id}$ and $\rho=\mathrm{Id}$. Since $D$ is nilpotent and $Df=df$, we have $D(df)=D(Df)=D^2f=0$; hence $D(dx^k)=0$ for coordinate functions, so $c^k{}_{ij}=0$ in every chart. By (L1) with $\rho=\mathrm{Id}$ and skew-symmetry, the bracket is the ordinary Lie bracket of vector fields (on coordinate vector fields both vanish, and the Leibniz rule determines it on all vector fields). Therefore $D=d$ by the recovery formula. This is archived Theorem 2.1(2).

### 4.3 Vanishing on functions: Lie-algebra structures on tangent spaces

If $Df=0$ for all $f$, then $A=0$ and $\rho=0$. By (L1), $[X,fY]=f[X,Y]$ and similarly $[fX,Y]=f[X,Y]$, so the bracket is $C^\infty(M)$-bilinear, i.e. a smooth family of skew-symmetric brackets
\[
\Lambda^2T_xM\longrightarrow T_xM,\qquad x\in M.
\]
Condition (L2) is automatic ($\rho=0$), and (L3) is exactly the Jacobi identity in each fibre. Conversely, every smooth family of Lie-algebra structures on the fibres $T_xM$ gives a nilpotent derivation with $Df=0$ by $D\alpha(X,Y)=-\alpha([X,Y])$ and the derivation extension; on $p$-forms (0.6) reduces to the fibre-wise Chevalley–Eilenberg differential of the Lie algebra $T_xM$.

**Explicit nonzero example (Heisenberg).** On an open subset of $\mathbb R^3$ with coordinates $(x,y,z)$ (or on $\mathbb T^3$), let $[\partial_x,\partial_y]=\partial_z$ and all other brackets among the coordinate basis vanish. This bracket satisfies Jacobi. Define
\[
Df=0,\qquad D(dx)=D(dy)=0,\qquad D(dz)=-dx\wedge dy,
\tag{4.7}
\]
and extend by graded Leibniz. Then $D$ is a degree-$+1$ graded derivation, $D\ne0$, $D\ne d$, and $D^2=0$: on $dz$ we have $D^2(dz)=-D(dx\wedge dy)=0$, and on all other generators it is immediate; on general forms use Lemma 2.4. This explicitly shows that nilpotent graded derivations without $A=\mathrm{Id}$ are abundant.

### 4.4 Invertible $A$: existence, uniqueness, and an explicit formula

Let $A:T^*M\to T^*M$ be a smooth bundle isomorphism and put $\rho=A^*:TM\to TM$. Define
\[
[X,Y]_\rho:=\rho^{-1}\bigl([\rho X,\rho Y]_{\mathrm{Lie}}\bigr).
\tag{4.8}
\]
Because $\rho$ is a $C^\infty(M)$-linear bundle isomorphism, skew-symmetry and $\mathbb R$-bilinearity are immediate. For (L1),
\[
\begin{aligned}
[X,fY]_\rho
&=\rho^{-1}\bigl([\rho X,f\rho Y]_{\mathrm{Lie}}\bigr)\\
&=\rho^{-1}\bigl(f[\rho X,\rho Y]_{\mathrm{Lie}}+(\rho X)(f)\rho Y\bigr)
=f[X,Y]_\rho+\rho(X)(f)\,Y.
\end{aligned}
\]
For (L2), $\rho([X,Y]_\rho)=[\rho X,\rho Y]_{\mathrm{Lie}}$ by definition. For (L3), $\rho$ is a bijection of $\Gamma(TM)$ and identifies $[\,\cdot\,,\cdot\,]_\rho$ with the ordinary Lie bracket; hence the Jacobiator is killed by the injective map $\rho$, so (L3) holds. Theorem A therefore produces a nilpotent $D$ with $D_0f=A(df)$. Conversely, if $D$ is any nilpotent derivation with $D_0f=A(df)$, then (L2) forces $\rho([X,Y])=[\rho X,\rho Y]_{\mathrm{Lie}}$, and since $\rho$ is invertible the bracket must be (4.8); the recovery formula gives uniqueness of $D$. Consequently:

> For every smooth bundle isomorphism $A:T^*M\to T^*M$, there exists exactly one nilpotent degree-$+1$ graded derivation $D$ with $Df=A(df)$ for all $f$. It is given by (0.6) with the bracket (4.8).

**Scalar case.** For $g\in C^\infty(M)$ and $A=g\,\mathrm{Id}$, (4.8) becomes
\[
[X,Y]_g=g[X,Y]_{\mathrm{Lie}}+X(g)Y-Y(g)X.
\tag{4.9}
\]
The corresponding derivation is (0.8): indeed (0.8) defines a degree-$+1$ graded derivation with $D_gf=g\,df$, and direct computation on a $p$-form gives
\[
D_g(D_g\alpha)=g\,d(g\,d\alpha-p\,dg\wedge\alpha)-(p+1)\,dg\wedge(g\,d\alpha-p\,dg\wedge\alpha)=0,
\]
because $d(dg\wedge\alpha)=-dg\wedge d\alpha$ and $dg\wedge dg=0$. Thus it agrees with the unique derivation above (when $g$ is nowhere zero; in fact (0.8) is nilpotent for every smooth $g$, and has $D_0f=g\,df$).

### 4.5 One dimension

Let $\dim M=1$ with local coordinate $x$. Then $\Omega^2(M)=0$. By Lemma 1.1, $Df=A(df)=a(x)f'(x)\,dx$ for a smooth $a$; necessarily $D(dx)=0$ and $D(\Omega^1(M))=0$. Hence every such $D$ is (0.9), and $D^2=0$ is automatic since $D^2f=D(a f'dx)=0$. In the Lie-algebroid picture, $\rho=a(x)\partial_x$ and $[u\partial_x,v\partial_x]=a(x)(uv'-vu')\partial_x$.

### 4.6 Obstruction from the anchor distribution

Because $[\rho X,\rho Y]_{\mathrm{Lie}}=\rho([X,Y])\in\operatorname{im}\rho$, the image distribution $\operatorname{im}\rho$ is involutive whenever $D$ is nilpotent. This gives a concrete obstruction on $A$: if $\operatorname{im}\rho$ is not involutive, no nilpotent derivation with $D_0=A\circ d$ exists.

**Explicit non-admissible $A$.** On $\mathbb R^3$ with coordinates $(x,y,z)$, define
\[
\rho\partial_x=\partial_x,\qquad
\rho\partial_y=\partial_y+x\,\partial_z,\qquad
\rho\partial_z=0.
\tag{4.10}
\]
Then $\operatorname{im}\rho$ is spanned by $X_1=\partial_x$ and $X_2=\partial_y+x\partial_z$, and
\[
[X_1,X_2]=\partial_z\notin\operatorname{im}\rho
\]
at every point (a vector in $\operatorname{im}\rho$ has the form $a\partial_x+b(\partial_y+x\partial_z)$, whose $\partial_z$-coefficient is $bx$; for $\partial_z$ this would require $b=1$ and $bx=1$, impossible for all $x$—at $x=0$ already). Thus $\operatorname{im}\rho$ is a contact-type non-integrable rank-$2$ distribution, and no nilpotent graded derivation $D$ can have $Df=A(df)$ with $A=\rho^*$. In coordinates $A(dx)=dx$, $A(dy)=dy$, $A(dz)=x\,dy$.

### 4.7 Constant coefficients on tori

Let $M=\mathbb T^n$ with coordinates $x^i\bmod 2\pi\mathbb Z$, and let $M_{\mathrm{mat}}=(M^k{}_i)\in\mathrm{Mat}_n(\mathbb R)$ be constant. Define
\[
D_M f=M_{\mathrm{mat}}(df),\qquad
D_M(dx^k)=0\quad(k=1,\dots,n),
\tag{4.11}
\]
and extend to all forms by graded Leibniz. In the coordinate system (4.1) this is $\rho^k{}_i=M^k{}_i$ (constant) and $c^k{}_{ij}=0$. Then (4.3) holds because all derivatives of $\rho$ vanish and $c=0$, and (4.4) is $0=0$. Hence $D_M^2=0$ by (4.5)–(4.6). If $M_{\mathrm{mat}}=\mathrm{Id}$, then $D_M f=df$ and $D_M(dx^k)=0$, so $D_M=d$. If $M_{\mathrm{mat}}\ne\mathrm{Id}$, then $D_M(x^k)=M(dx^k)\ne dx^k$ for some $k$, so $D_M\ne d$. Thus all constant endomorphisms produce nilpotent graded derivations; for $M_{\mathrm{mat}}$ invertible they are the unique ones with $D_0f=M(df)$ by §4.4.

---

## 5. Relation to the spectral fractional construction

The spectral fractional operator $d^{(s)}=dA_s$ of archived Definition 1.2 is nilpotent for every $s>0$ but is not a degree-$+1$ graded derivation for $s\ne1$: the archived circle computation (Proposition 4.1) gives the nonzero Leibniz defect $(1-2^{s-1})\sin(2x)$ for $s\ne1$. Theorem A confirms that the obstruction is structural: every nilpotent degree-$+1$ graded derivation is a classical first-order Lie-algebroid differential on $TM$, and the only one whose action on functions is $d$ is $d$ itself. In particular no nonlocal spectral fractional operator can be a graded derivation with the Leibniz rule; this sharpens the no-go result of archived Corollary 2.2.

---

## 6. Deterministic verification

The script `verify.py` (run with Python 3; `sympy`) performs exact symbolic checks in a small polynomial differential-form algebra and prints its results to `verify_output.txt`, ending with `ALL CHECKS PASSED`. It verifies in particular:

1. the component formulas (4.5)–(4.6) on arbitrary polynomial $\rho,c$ and on a non-Jacobi triple of structure constants;
2. nilpotence and $p$-form formula (0.8) for the scalar family $D_g$ in dimension $3$;
3. recovery of the bracket (4.9) from $D_g$;
4. the zero-anchor Heisenberg derivation (4.7), verifying $D\ne0$, $Df=0$, $D^2=0$ and Jacobi;
5. nilpotence of the constant-matrix family (4.11) for an invertible non-scalar $M$, and $D_M\ne d$;
6. the invertible nonconstant anchor formula (4.8) on a polynomial $\rho$ in dimension $2$, including (L1), (L2), Jacobi and $D^2=0$; and failure of the naive $D(dx^k)=0$ choice when $\rho$ is nonconstant;
7. the one-dimensional family (0.9);
8. the non-integrable contact obstruction (4.10);
9. the rigidity implication $D_0=d,\ D^2=0\Rightarrow D=d$ at the level of the coordinate equations.

---

## 7. Scope and limitations

This report classifies **degree-$+1$ graded derivations** of the smooth de Rham algebra. It does not classify arbitrary nilpotent first-order operators that fail the graded Leibniz rule; those include the spectral fractional $d^{(s)}$ and are not determined by a Lie-algebroid structure. It also does not treat twisted bundles, boundary conditions, supersymmetric extensions, or integral/restricted fractional Laplacians (the other open points of Part I). No statement about fractional eta invariants is made. No claim of literature priority is made; the classical Chevalley–Eilenberg/Lie-algebroid context is recorded in `sources.md`, and all results above are proved self-containedly.
