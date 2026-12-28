# Fractional Hasse–Schmidt parameterizations and a formal-group obstruction on elliptic curves in characteristic $p$

## Abstract

Let $k$ be a perfect field of characteristic $p>0$. We define a fractional Hasse–Schmidt root of an iterative Hasse–Schmidt derivation $\theta:A\to A[[T]]$ as a factorization of the formal additive-group parameter through a formal endomorphism $\phi$ of $\widehat{\mathbb G}_a$:
\[
  \theta(a)=\eta(a)\big|_{T\mapsto\phi(T)}.
\]
We classify all such factorizations completely in terms of the $p$-adic Frobenius level of $\theta$. We then prove two complementary results for elliptic curves $E/k$ ($k$ algebraically closed of characteristic $p$):

1. If $\delta$ is a nonzero regular derivation on $E$, then $\delta^p=0$ if and only if $E$ is supersingular (the Hasse-invariant criterion).
2. Nevertheless, **there is no nonzero regular iterative Hasse–Schmidt derivation on any elliptic curve** $\mathcal O_E\to\mathcal O_E[[T]]$, supersingular or not. Such a derivation would define a formal homomorphism $\widehat{\mathbb G}_a\to\widehat E$, which is impossible because $[p]$ on an elliptic formal group has finite nonzero height.

Thus the supersingular condition supplies the necessary first-order $p$-nilpotence but is not sufficient for a global iterative extension. The classification of fractional parameter roots is sharp: on $\mathbb P^1$ the derivations $\theta_e(x)=x+T^{p^e}$ have level exactly $e$, and the level threshold is realized. Exact computations over $\mathbb F_5$ verify the Hasse-invariant identity, the failure of the naive truncated divided-power construction beyond degree $p$, and the level of a $\mathbb P^1$ model.

---

## 1. Iterative Hasse–Schmidt derivations and fractional parameter roots

Let $k$ be a perfect field of characteristic $p>0$. For a commutative $k$-algebra $A$, an **iterative Hasse–Schmidt derivation** (ID) is a $k$-algebra homomorphism
\[
  \theta:A\longrightarrow A[[T]],\qquad
  \theta(a)=\sum_{n\ge0}\theta^{(n)}(a)T^n,
\]
with $\theta^{(0)}=\operatorname{id}_A$ and
\[
  \theta^{(i)}\circ\theta^{(j)}
  =\binom{i+j}{i}\theta^{(i+j)}
  \qquad(i,j\ge0).
  \tag{1}
\]
Equivalently, $\theta_U[[T]]\circ\theta_T=\theta_{T+U}$. The coefficients satisfy the divided Leibniz rule
\[
  \theta^{(n)}(ab)=\sum_{i=0}^n\theta^{(i)}(a)\theta^{(n-i)}(b).
  \tag{2}
\]

A **formal endomorphism of the additive formal group** is a series
$\phi(T)\in T\,k[[T]]$ with $\phi(S+T)=\phi(S)+\phi(T)$. If $\eta$ is an ID, define
\[
  (\phi^*\eta)(a):=\eta(a)\big|_{T\mapsto\phi(T)}.
  \tag{3}
\]
Because $\phi$ is additive, $\phi^*\eta$ is again an ID. When $\theta=\phi^*\eta$, we call $\eta$ a **$\phi$-fractional Hasse–Schmidt derivation** of $\theta$. For $\phi(T)=rT$ this is scalar fractional time division; for $\phi(T)=T^{p^s}$ it is a purely inseparable Frobenius division.

### Lemma 1 (base-$p$ factorization and Frobenius level)

Let $\theta$ be an ID over a perfect field of characteristic $p$.

1. For $m=\sum_{i\ge0}m_i p^i$, $0\le m_i<p$,
   \[
     \theta^{(m)}
     =\frac{1}{\prod_i m_i!}
       \prod_{i\ge0}\bigl(\theta^{(p^i)}\bigr)^{m_i}.
     \tag{4}
   \]
   In particular, if every $\theta^{(p^i)}=0$, then $\theta$ is trivial.
2. If $\theta$ is nontrivial, there is a unique finite integer $e=\operatorname{lev}(\theta)\ge0$ such that
   \[
     \theta^{(p^e)}\ne0,\qquad
     \theta^{(p^i)}=0\quad(0\le i<e).
     \tag{5}
   \]
   Then $\theta^{(m)}=0$ unless $p^e\mid m$, and
   \[
     \eta^{(r)}:=\theta^{(p^e r)}\qquad(r\ge0)
     \tag{6}
   \]
   defines an ID $\eta$ with $\eta^{(1)}\ne0$ and
   \[
     \theta(a)=\eta(a)\big|_{T\mapsto T^{p^e}}.
     \tag{7}
   \]
3. For $s\ge0$, a nontrivial ID $\theta$ admits an $F^s$-root, where $F^s(T)=T^{p^s}$, if and only if $s\le\operatorname{lev}(\theta)$. The root is unique. The trivial ID admits the trivial root for every $s$.

#### Proof

Since $\binom{i+j}{i}=\binom{i+j}{j}$, all $\theta^{(n)}$ commute. For $0\le m<p$, induction with $\theta^{(1)}\theta^{(m-1)}=m\,\theta^{(m)}$ gives
$(\theta^{(1)})^m=m!\,\theta^{(m)}$. By Lucas's theorem,
\[
  \binom{(m+1)p^i}{p^i}\equiv m+1\pmod p
  \qquad(0\le m<p-1),
\]
so
\[
  \bigl(\theta^{(p^i)}\bigr)^m=m!\,\theta^{(m p^i)}.
  \tag{8}
\]
For indices with disjoint base-$p$ digit supports, Lucas's theorem makes the binomial coefficient in (1) equal to $1$ modulo $p$. Multiplying (8) over the base-$p$ digits yields (4), and existence/uniqueness of $e$ follows immediately from (4). Formula (4) also forces $\theta^{(m)}=0$ whenever $p^e\nmid m$.

For $\eta$ in (6), the Leibniz rule follows by extracting the coefficient of $T^{p^e r}$ from (2), since all non-multiple indices vanish. The iterative rule follows from
\[
  \binom{p^e(i+j)}{p^e i}\equiv\binom{i+j}{i}\pmod p,
  \tag{9}
\]
again by Lucas's theorem. Finally, if $\theta=(F^s)^*\zeta$, then $\theta^{(p^e)}\ne0$ forces $p^s\mid p^e$, i.e. $s\le e$; conversely for $s\le e$ the coefficients $\zeta^{(r)}:=\theta^{(p^s r)}$ define an ID by the same argument. Uniqueness is coefficientwise. $\square$

### Lemma 2 (formal endomorphisms of $\widehat{\mathbb G}_a$)

Every additive series $\phi(T)\in T\,k[[T]]$ over a perfect field $k$ of characteristic $p$ has the form
\[
  \phi(T)=\sum_{i\ge0}a_iT^{p^i}.
  \tag{10}
\]
If $a_0\ne0$, then $\phi$ is an automorphism. If $a_0=0$ and $\phi\ne0$, there is a unique $s\ge1$ and a formal automorphism $\psi$ with
\[
  \phi(T)=\psi\!\left(T^{p^s}\right).
  \tag{11}
\]

#### Proof

In $\phi(T+U)=\phi(T)+\phi(U)$, the coefficient of $T^jU^{n-j}$ is $\binom nj a_n$ for $1\le j<n$, and must vanish. If $n$ is not a power of $p$, choose $j=p^r$ at a base-$p$ digit where either the digit is $\ge2$ or another nonzero digit exists; then $\binom nj\not\equiv0\pmod p$, so $a_n=0$. The inverse statement in the case $a_0\ne0$ is formal inversion. In the remaining case, factor out the smallest power $T^{p^s}$; the remaining series has nonzero linear coefficient and is an automorphism. $\square$

### Theorem A (classification of all fractional parameter roots)

Let $A$ be a commutative $k$-algebra with $k$ perfect of characteristic $p>0$, and let $\theta$ be an ID on $A$.

1. Let $\phi\ne0$ be an additive formal series, written $\phi(T)=\psi(T^{p^s})$ with $\psi$ an automorphism; set $s=0$ when $\phi'(0)\ne0$. A $\phi$-fractional ID $\eta$ satisfying $\theta=\phi^*\eta$ exists if and only if either $\theta$ is trivial or $s\le\operatorname{lev}(\theta)$. In that case it is unique.
2. For $s\ge0$, the purely inseparable $T\mapsto T^{p^s}$ root exists uniquely exactly up to the Frobenius level of $\theta$. In particular, a reduced ID ($\operatorname{lev}(\theta)=0$) has no Frobenius-$p$ root.
3. For scalar division $[r](T)=rT$, $r\in\mathbb Z$:
   * if $p\nmid r$, then $[r]$ is an automorphism and every ID has a unique $[r]$-root;
   * if $p\mid r$, then $[r]=0$ in $k$, so only the trivial ID can be written as $[r]^*\eta$.

#### Proof

If $\phi'(0)\ne0$, set $\eta:=(\phi^{-1})^*\theta$; this is the unique solution. In general write $\phi=\psi\circ F^s$ with $\psi$ invertible. Pulling back by the inverse automorphism reduces $\theta=\phi^*\eta$ to the equation $\theta=(F^s)^*\zeta$, and Lemma 1(3) applies. For $[r]$ with $p\nmid r$, invertibility gives existence and uniqueness. For $p\mid r$, $[r](T)=rT=0$, so $([r]^*\eta)(a)=\eta(a)|_{T=0}=a$ for every $\eta$; hence only the trivial ID is possible (and then the root is not unique). $\square$

---

## 2. Elliptic curves in characteristic $p$

Let $k$ be algebraically closed of characteristic $p>0$, let $E/k$ be a smooth elliptic curve with origin $O$, and let $D$ be the translation-invariant global regular derivation corresponding to the invariant vector field. A **regular ID** on $E$ means a sheaf homomorphism
\[
  \theta:\mathcal O_E\longrightarrow\mathcal O_E[[T]]
\]
over $k$, reducing to the identity at $T=0$ and satisfying (1). Equivalently every coefficient $\theta^{(n)}$ maps every local ring $\mathcal O_{E,P}$ into itself.

### Proposition 3 (Hasse $p$-curvature of regular derivations)

The space $H^0(E,T_E)$ is one-dimensional over $k$, and
\[
  D^p=c_E D
  \tag{12}
\]
for a scalar $c_E\in k$ with
\[
  c_E=0\quad\Longleftrightarrow\quad E\text{ is supersingular}.
  \tag{13}
\]
Consequently, for any nonzero global regular derivation $\delta=aD$ ($a\in k^\times$),
\[
  \delta^p=0\quad\Longleftrightarrow\quad E\text{ is supersingular}.
  \tag{14}
\]

#### Proof

Since $D$ is a derivation and the characteristic is $p$, the $p$-th iterate $D^p$ is again a derivation. It is global and regular. Riemann–Roch on the genus-one curve gives $\deg T_E=0$ and $\dim_k H^0(E,T_E)=1$, so $D^p=c_ED$. The vanishing $c_E=0$ is precisely the vanishing of the Hasse invariant, equivalent to supersingularity. Finally $(aD)^p=a^pD^p$ since $a$ is a constant, giving (14). $\square$

### Theorem B (no regular iterative derivation on an elliptic curve)

Every regular ID $\theta:\mathcal O_E\to\mathcal O_E[[T]]$ on an elliptic curve $E/k$ is trivial.

#### Proof

Assume $\theta$ is a regular ID. For each $n\ge1$, let $R_n=k[T]/(T^n)$ and reduce $\theta$ modulo $T^n$. Since $\theta$ is a sheaf map, this gives an $R_n$-algebra endomorphism of $\mathcal O_{E_{R_n}}$ whose reduction modulo $(T)$ is the identity. Because $E$ is smooth and proper, an endomorphism of $E_{R_n}$ which is the identity on the special fiber is an automorphism (infinitesimal lifting, or Nakayama applied to the sheaf map). Thus it comes from an $R_n$-automorphism of $E$.

The identity component of the automorphism scheme $\operatorname{Aut}(E)$ is the translation group $E$ itself. Since our automorphism reduces to the identity, it must be translation by a unique point
\[
  P_n\in E(R_n)
  \]
with $P_n\equiv0\pmod T$. Compatibility with reduction for varying $n$ gives a formal point
\[
  P\in E(k[[T]]),\qquad P(0)=O,
\]
or equivalently a morphism of formal schemes $\operatorname{Spf}k[[T]]\to\widehat E$.

The iterative identity $\theta_{T+U}=\theta_T$ composed with translations gives
\[
  P(T+U)=P(T)+_E P(U).
  \tag{15}
\]
Taking $U=T$ and repeating $p$ times yields
\[
  P(pT)=[p]_E(P(T)).
  \tag{16}
\]
But $pT=0$ in characteristic $p$, so $P(pT)=P(0)=O$. Hence
\[
  [p]_E(P(T))=O.
  \tag{17}
\]
Let $Z$ be a local parameter at the origin of $E$. The formal group law of an elliptic curve has finite positive height $h\in\{1,2\}$, so the formal series expressing multiplication by $p$,
\[
  [p](Z)=uZ^{p^h}+\text{(higher terms)},\qquad u\ne0,
  \tag{18}
\]
is nonzero. If $P$ were nonzero, its local coordinate $z(T)=P^*(Z)\in T\,k[[T]]$ would have finite order $r\ge1$. Then the leading term of $[p](z(T))$ would be $u\,(cT^r)^{p^h}\ne0$, contradicting (17). Therefore $z(T)=0$, hence $P(T)=O$ identically, every automorphism is the identity, and $\theta$ is trivial. $\square$

### Remark 4 (why naive truncated exponential fails)

Because $D^p=0$ on a supersingular curve, a tempting formula is
\[
  \theta_{\rm naive}^{(n)}=
  \begin{cases}
    D^n/n!, & 0\le n<p,\\
    0, & n\ge p.
  \end{cases}
  \tag{19}
\]
For $n\ge p$, however, the divided Leibniz identity requires cancellation among terms with $i,j<p$ and $i+j\ge p$, and $D^{i+j}=0$ does not force the corresponding product $(D^ix/i!)(D^jy/j!)$ to vanish. The verification below shows explicitly on $y^2=x^3+1$ over $\mathbb F_5$ that (19) respects the curve relation only through low order and fails at $T^7$ and $T^8$. Theorem B explains the global reason: no nonzero regular ID exists on $E$, so no choice of higher coefficients can repair (19).

### Proposition 5 (sharp examples on $\mathbb P^1$)

For every $e\ge0$, there is a regular ID $\theta_e$ on $\mathbb P^1_k$ with level exactly $e$. In the affine coordinate $x$,
\[
  \theta_e(x)=x+T^{p^e}.
  \tag{20}
\]
It is regular at infinity: for $u=1/x$,
\[
  \theta_e(u)=\frac{1}{x+T^{p^e}}
  =\frac{u}{1+uT^{p^e}}
  =\sum_{n\ge0}(-1)^n u^{n+1}T^{p^e n}
  \in \mathcal O_{\mathbb P^1,\infty}[[T]].
  \tag{21}
\]
Iterativity follows from $(T+U)^{p^e}=T^{p^e}+U^{p^e}$. The first nonzero coefficient is at $T^{p^e}$, so $\operatorname{lev}(\theta_e)=e$. By Theorem A, $\theta_e$ admits a Frobenius-$F^j$ root exactly for $0\le j\le e$, and scalar $[r]$-roots exactly for $p\nmid r$.

---

## 3. Deterministic verification

`verify.py` uses exact arithmetic in $\mathbb F_5$ only; there is no randomness or floating point. It checks:

1. On
   \[
     E_{\mathrm{ord}}:y^2=x^3+x+1,\qquad
     E_{\mathrm{ss}}:y^2=x^3+1
   \]
   over $\mathbb F_5$, with $D(x)=2y$, $D(y)=3x^2+a$:
   \[
     D^5=2D\quad(E_{\mathrm{ord}}),\qquad
     D^5=0\quad(E_{\mathrm{ss}}).
   \]
   These scalars equal the Hasse coefficients $[x^4](x^3+ax+b)^2=2a$: $2$ and $0$, respectively.
2. The naive truncated candidate (19) on $E_{\mathrm{ss}}$ fails the curve relation at exact $T$-degrees $7$ and $8$ when products are computed to order $T^{10}$.
3. On $\mathbb P^1$, the model $\theta_1(x)=x+T^5$ has coefficient $0$ at $T$ and coefficient $1$ at $T^5$, confirming level exactly $1$.
4. For additive formal series modulo $T^6$ in characteristic $5$, coefficients at $T^2,T^3,T^4$ are forced to vanish while the $T^5$ coefficient is free.

The saved output is `verify_output.txt`, ending in `ALL CHECKS PASSED`.

---

## 4. Proof status and imported facts

### Proved in this note

* Base-$p$ factorization and Frobenius-level classification (Lemma 1).
* Classification of additive formal series over a perfect field and all fractional parameter roots (Lemma 2, Theorem A).
* The Hasse $p$-curvature identity for regular derivations and its consequence $\delta^p=0\iff$ supersingular (Proposition 3).
* The global formal-group obstruction: no nonzero regular ID on an elliptic curve (Theorem B), including the failure of the naive truncation (Remark 4).
* Explicit regular IDs of every Frobenius level on $\mathbb P^1$ (Proposition 5).

### Imported classical facts

* Riemann–Roch and $\dim H^0(E,T_E)=1$ for genus-one curves.
* The identity $D^p=c_ED$ for the invariant derivation and $c_E=0\iff E$ supersingular (Hasse invariant/$p$-curvature).
* The identity component of $\operatorname{Aut}(E)$ is the translation group $E$.
* The formal group of an elliptic curve has finite positive height $h\in\{1,2\}$, so $[p](Z)\ne0$ with leading term a nonzero multiple of $Z^{p^h}$.
* Lucas's theorem for binomial coefficients.

These are identified in `sources.md`.

### Conjectural statements

None. Every claim stated as a theorem or proposition is proved under its explicit hypotheses; the finite-field computations are deterministic checks of algebraic identities.

---

## 5. Scope

The no-go theorem is for **regular** IDs, i.e. coefficients in the structure sheaf of the projective curve. On the meromorphic function field $k(E)$ there are many more Hasse–Schmidt objects (for example, any separating coordinate can be used to construct a derivation with $\delta(H)=1$ and $\delta^p=0$); those coefficients need not be regular at all points, and the global formal-group argument does not apply to them. The note does not classify arbitrary meromorphic iterative derivations on elliptic function fields and makes no claim in that direction.
