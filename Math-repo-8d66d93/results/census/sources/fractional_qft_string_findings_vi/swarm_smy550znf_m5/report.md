# All-orders vanishing of the MS field renormalization in fractional $\Phi^4$ for $0<s<1$

**Member:** m5 (swarm `smy550znf`, direction d4 / target QFT5).  
**Files:** `report.md`, `sources.md`, `verify.py`, `verify_output.txt`.

**Status.** Complete proof of Theorem 1 (all-orders vanishing of the minimal-subtraction
field renormalization constant $Z_\phi$ and of $\gamma_\phi$ for every $0<s<1$), of its
four-loop consequence at $s=3/4$, and of the sharp boundary failure at $s=1$.  The
deterministic script `verify.py` checks the power-counting identities, the Gamma-factor
regularity, the topology classification through four loops, and the $s=1$ boundary;
its saved output ends in `ALL CHECKS PASSED`.  No literature-priority claim is made.

---

## 0. Summary of results

We consider the Euclidean massless fractional quartic scalar theory with kinetic operator
$(-\Delta)^s$, propagator
\[
G(k)=\frac{1}{(k^2)^s},
\]
quartic interaction $\frac{g_B}{4!}\phi_B^4$, and dimension
\[
d=4s-2\varepsilon
\]
with $s$ fixed.  In this dimension the quartic coupling is marginal at $\varepsilon=0$
and has mass dimension $2\varepsilon$ for $\varepsilon\ne0$.  The bare and renormalized
fields and couplings are related by
\[
\phi_B=Z_\phi^{1/2}\phi,\qquad
g_B=\mu^{2\varepsilon}Z_g(\varepsilon,g)\,g,
\]
with minimal subtraction (MS): both $Z_\phi$ and $Z_g$ are formal Laurent series in
$\varepsilon^{-1}$ with all finite parts set to zero.

### Theorem 1 (all-orders vanishing of MS field renormalization for $0<s<1$)

Let $0<s<1$ be real and $d=4s-2\varepsilon$.  For the massless fractional $\Phi^4$
theory in the MS scheme just specified, the 1PI two-point renormalization constant is
identically
\[
\boxed{\;Z_\phi(\varepsilon,g)=1\quad\text{(all orders in }g\text{),}\;}
\tag{1.1}
\]
i.e. every coefficient of $g^n$, $n\ge1$, in $Z_\phi$ is zero as a Laurent series in
$\varepsilon^{-1}$.  Equivalently, the MS field anomalous dimension vanishes
identically:
\[
\boxed{\;\gamma_\phi(g):=\lim_{\varepsilon\to0}\frac12\,\beta(g)\,\partial_g\log Z_\phi(\varepsilon,g)=0
\quad\text{to all orders in }g.\;}
\tag{1.2}
\]

### Corollary 1 (four-loop field anomalous dimension at $s=3/4$)

At the marginal fractional $\Phi^4_3$ point
\[
s=\frac34,\qquad d=3-2\varepsilon,
\]
Theorem 1 gives
\[
Z_\phi(\varepsilon,g)=1+0\cdot g+0\cdot g^2+0\cdot g^3+0\cdot g^4+O(g^5)
\qquad\text{(in fact the series is exactly }1\text{),}
\tag{1.3}
\]
and
\[
\gamma_\phi(g)=0\cdot g^3+0\cdot g^4+0\cdot g^5+\cdots .
\tag{1.4}
\]
In particular the four-loop (order $g^4$) MS field anomalous dimension coefficient at
$s=3/4$ is exactly zero.  This strengthens the archived three-loop statement
$Z_\phi=1+O(g^4)$, $\gamma_\phi=O(g^4)$ to all orders and settles the previously open
four-loop field-renormalization point.  No statement is made here about the three-loop
quartic beta coefficient $b_3$.

### Theorem 2 (sharp failure at the local point $s=1$)

The restriction $s<1$ in Theorem 1 is sharp.  At $s=1$, $d=4-2\varepsilon$, the overall
two-point Feynman-parameter factor is $\Gamma(-1+V\varepsilon)$ (for a 2-point graph
with $V$ quartic vertices), which has a pole at $\varepsilon=0$.  In particular the
two-loop sunset self-energy produces a nonvanishing MS field counterterm
\[
Z_\phi(\varepsilon,g)
=1-\frac{g^2}{24\,\varepsilon\,(4\pi)^4}+O(g^3,\varepsilon^0 g^2),
\tag{1.5}
\]
in agreement with the standard local $\varphi^4_4$ two-loop result and with the
archived consistency check.  Thus $Z_\phi=1$ is a feature of the non-integer fractional
range $0<s<1$ and does not extend to the local endpoint $s=1$.

---

## 1. Conventions and classical inputs

We use the same conventions as the archived one-loop, two-loop and three-loop fractional
$\Phi^4_3$ reports.  In particular:

* Loop measure $\displaystyle\int\frac{d^dk}{(2\pi)^d}$; Euclidean off-shell external
  momenta, so $P^2>0$ for the 1PI two-point function at generic Euclidean $P$; the
  interaction vertex is $-g_B$ and the 1PI effective-action vertices carry the
  alternating sign $(-1)^{V+1}$ relative to the tree term.  Signs and Wick coefficients
  are irrelevant for the all-orders vanishing theorem, which is purely an analyticity
  statement about the Feynman integrals in each graph.
* Dimensional regularization with $d=4s-2\varepsilon$ and MS as in the display above.
  Massless scaleless integrals vanish.  Equivalently, in the massless theory a
  one-vertex tadpole subgraph vanishes and we may restrict to connected 1PI graphs
  without self-loops.
* At $s=3/4$, $d=3-2\varepsilon$, both archived fractional kinetic models A and B have
  the same massless propagator $(k^2)^{-3/4}$, so the MS ultraviolet constants considered
  here are common to both.

We import as classical the following standard facts on massless Feynman integrals
(see `sources.md` for a precise separation of classical, archived and new material).

**(C1) Feynman-parameter formula.**  For a connected 1PI graph $G$ with $V$ quartic
vertices, $E$ external legs, $I$ internal edges all carrying the propagator
$(k^2)^{-s}$, and $L=I-V+1$ loops, put $S=Is$ and $d=4s-2\varepsilon$.  Then
\[
I_G(p;\varepsilon)
=(4\pi)^{-dL/2}\,\frac{\Gamma(S-dL/2)}{\Gamma(s)^I}
\int_{\Delta_{I-1}}\prod_{e=1}^{I}d\alpha_e\,\alpha_e^{s-1}\;
U(\alpha)^{\,S-d(L+1)/2}\;
F(\alpha,p)^{\,dL/2-S},
\tag{1.6}
\]
where $\Delta_{I-1}=\{\alpha_e\ge0,\ \sum_e\alpha_e=1\}$, $U$ is the first Symanzik
polynomial (homogeneous of degree $L$) and $F$ is the second Symanzik polynomial
(homogeneous of degree $L+1$).  This is obtained from Feynman parametrization and the
$L$-fold Gaussian momentum integration; it is the standard formula already used in the
archived one-loop and two-loop reports.

**(C2) BPHZ/Hepp analyticity theorem.**  In dimensional regularization, after applying
the forest (R-operation) subtraction of all proper 1PI renormalization parts of $G$
(with the MS counterterms), every Hepp sector of the remaining parametric integral is
absolutely convergent at $\varepsilon=0$, except possibly for the single overall-scale
integral whose divergence is exactly the Gamma factor $\Gamma(S-dL/2)$ of (1.6).
Consequently, if $\Gamma(S-dL/2)$ is holomorphic at $\varepsilon=0$, the subtracted
graph is holomorphic at $\varepsilon=0$; if $\Gamma(S-dL/2)$ has a simple pole at
$\varepsilon=0$, the subtracted graph has at most that pole and its residue is local
(momentum-independent in the sense of power counting).  This is the standard
Hepp--Speer--BPHZ convergence theorem for massless graphs in dimensional regularization.
For the reader's convenience we recall the mechanism in §2: subdivergences correspond
to boundary strata of the simplex and are removed by forest subtraction, while the
all-scales corner produces precisely the prefactor $\Gamma(S-dL/2)$.

---

## 2. Power counting in Feynman parameters

### Lemma 1 (overall Gamma factor for 2-point and 4-point graphs)

Let $G$ be a connected 1PI graph with $V$ quartic vertices, all internal propagators
$(k^2)^{-s}$, in $d=4s-2\varepsilon$.

1. If $G$ has $E=2$ external legs, then $I=2V-1$, $L=V$, and
   \[
   \boxed{\;S-\frac{dL}{2}=(2V-1)s-\frac{(4s-2\varepsilon)V}{2}=-s+V\varepsilon .\;}
   \tag{2.1}
   \]
2. If $G$ has $E=4$ external legs, then $I=2V-2$, $L=V-1$, and
   \[
   \boxed{\;S-\frac{dL}{2}=(2V-2)s-\frac{(4s-2\varepsilon)(V-1)}{2}
   =\varepsilon(V-1).\;}
   \tag{2.2}
   \]
3. If $E\ge6$, the superficial degree of divergence is strictly negative at $s\ge0$,
   so such subgraphs are UV convergent.

**Proof.**  Quartic vertices satisfy $4V=2I+E$, hence $I=2V-E/2$ and
$L=I-V+1=V-E/2+1$.  Substituting into $S-dL/2=Is-dL/2$ gives
\[
Is-\frac d2 L
=s\Bigl(2V-\frac E2\Bigr)-\frac{4s-2\varepsilon}{2}
\Bigl(V+1-\frac E2\Bigr)
= -s +\frac{sE}{2}-\varepsilon\Bigl(V+1-\frac E2\Bigr).
\]
For $E=2$ this is $-s+V\varepsilon$; for $E=4$ it is $\varepsilon(V-1)$.  For $E\ge6$,
$S-dL/2\le -2s+\dots<0$ and the momentum-space superficial degree is
$\omega=dL-2sI=2(S-dL/2)\le -4s<0$ at $\varepsilon=0$. $\square$

### Remark 1 (the mechanism)

For $E=2$, the overall Gamma factor is $\Gamma(-s+V\varepsilon)$.  Since $0<s<1$, the
number $-s$ is not a nonpositive integer, so
\[
\Gamma(-s+V\varepsilon)=\Gamma(-s)\bigl(1+V\varepsilon\,\psi(-s)+\cdots\bigr)
\]
is holomorphic (and nonzero) at $\varepsilon=0$ for every $V\ge1$.  By contrast, for
$E=4$, $\Gamma(\varepsilon(V-1))$ has a simple pole at $\varepsilon=0$ with residue
$1/(V-1)$, which is the origin of the coupling renormalization $Z_g$.

This elementary difference is the whole source of Theorem 1: a 2-point graph can only
have poles from its proper subdivergences, never from its own overall scale integral.
At $s=1$, $\Gamma(-1+V\varepsilon)$ has a pole for every $V\ge2$, and the argument
breaks down exactly at the local point.

---

## 3. BPHZ induction and proof of Theorem 1

We work in the MS scheme with formal coupling renormalization
\[
Z_g(\varepsilon,g)=1+\sum_{n\ge1}z_n(\varepsilon)g^n,
\qquad
Z_\phi(\varepsilon,g)=1+\sum_{n\ge1}c_n(\varepsilon)g^n,
\]
with $z_n,c_n\in\varepsilon^{-1}\mathbb C[\varepsilon^{-1}]$.  We prove by induction
on $n$ that $c_n=0$ for all $n$.

Before the induction we record the two consequences of Lemma 1 and the BPHZ/Hepp
theorem (C2) that drive it.

### Lemma 2 (no overall pole for subtracted 2-point graphs)

Let $0<s<1$ and let $G$ be a connected 1PI 2-point graph with $V$ quartic vertices.
Let $R$ denote the forest subtraction of all proper 1PI subgraphs of $G$ whose
counterterms have been fixed at lower order (coupling counterterms from $Z_g$, and
field counterterms from $Z_\phi$ up to order $V-1$).  Then the subtracted amplitude
$I_G^R(P;\varepsilon)$ is holomorphic at $\varepsilon=0$ for generic Euclidean
$P^2>0$.  In particular, its pole part is zero.

**Proof.**  In the Feynman-parameter representation (1.6), the prefactor is
$(4\pi)^{-dL/2}\Gamma(-s+V\varepsilon)/\Gamma(s)^I$ by (2.1).  By (C2), after the
forest subtraction every Hepp sector of the remaining parametric integral is
absolutely convergent at $\varepsilon=0$ apart from the overall-scale variable, whose
integration produces exactly $\Gamma(-s+V\varepsilon)$.  Since $0<s<1$,
$\Gamma(-s+V\varepsilon)$ is holomorphic at $\varepsilon=0$; hence the subtracted
amplitude is holomorphic there. $\square$

### Lemma 3 (existence of the MS coupling counterterms)

For every $0<s<1$ and every order $V\ge2$, the connected 1PI 4-point graphs of the
fractional $\Phi^4$ theory have overall Feynman-parameter factor
$\Gamma(\varepsilon(V-1))$ and, after subtracting their proper subdivergences, their
simple pole is momentum-independent.  Hence there exists a unique formal MS series
$Z_g(\varepsilon,g)$ which makes the renormalized 1PI 4-point function finite order by
order.

**Proof.**  By (2.2), the prefactor is
$(4\pi)^{-dL/2}\Gamma(\varepsilon(V-1))/\Gamma(s)^I$, with a simple pole of residue
$1/(V-1)$.  The second Symanzik polynomial enters (1.6) with exponent
$dL/2-S=-\varepsilon(V-1)$.  At $\varepsilon=0$ this exponent vanishes, so the residue
of the simple pole is obtained from the $\varepsilon=0$ parametric integral with the
external-momentum-dependent factor $F^0=1$; hence it is independent of the external
momenta (and of the mass scale $\mu$ after the standard rescaling).  It is therefore
proportional to the local quartic monomial and is cancelled by the MS counterterm
$z_{V-1}$ in $g_B=\mu^{2\varepsilon}Z_g g$ in the forest expansion.  The same
Hepp/BPHZ argument as in Lemma 2 shows that after this subtraction only the simple
overall pole remains, so the recursive construction of $Z_g$ exists and is unique in
MS. $\square$

### Proof of Theorem 1

We prove by induction on $n\ge1$ that $c_n(\varepsilon)=0$.

**Base $n=1$.**  The 1PI two-point function starts at two vertices (the one-vertex
2-point graph is a tadpole and vanishes as a scaleless massless integral).  Hence
$c_1=0$.

**Induction step.**  Assume $c_1=\cdots=c_{n-1}=0$.  Consider the coefficient of
$g^n$ in the renormalized 1PI two-point function
\[
\Gamma_R^{(2)}(P;g,\varepsilon)
=Z_\phi(\varepsilon,g)\,\Gamma_B^{(2)}\bigl(P;g_B=\mu^{2\varepsilon}Z_g g,\varepsilon\bigr).
\tag{3.1}
\]
The unknown counterterm $c_n(\varepsilon)$ enters at order $g^n$ only through the term
$c_n(\varepsilon)\,P^{2s}$ obtained by multiplying the tree-level two-point vertex
$P^{2s}$ by $Z_\phi$.  All other contributions at order $g^n$ are sums of bare 1PI
2-point graphs with $V\le n$ quartic vertices plus insertions of the already known
coupling counterterms $z_k$ ($k<n$) and (by the induction hypothesis) no field
counterterms at orders $<n$.  This collection is exactly the MS forest expansion of
the 2-point amplitudes of order $\le n$ with respect to their proper subgraphs.

For every graph $G$ in that expansion, its proper subdivergences are subtracted by the
forest counterterms.  By Lemma 2, the subtracted amplitude $I_G^R(P;\varepsilon)$ is
holomorphic at $\varepsilon=0$.  Summing over all graphs and counterterm insertions of
order $n$ therefore gives a holomorphic function of $\varepsilon$ at $\varepsilon=0$,
independent of $c_n$ (since $c_n$ multiplies the tree term only).  Since the
renormalized two-point function must be finite in MS, the coefficient $c_n$ must equal
minus the pole part of this holomorphic function, i.e. $c_n=0$.  This closes the
induction.

Thus $Z_\phi(\varepsilon,g)=1$ as a formal power series in $g$, proving (1.1).
Differentiating the identity $\log Z_\phi=0$ gives $\partial_g\log Z_\phi=0$, hence
(1.2). $\square$

### Proof of Corollary 1

Set $s=3/4$ in Theorem 1.  Then (1.1) reads $Z_\phi(\varepsilon,g)=1$ identically;
expanding in $g$ gives (1.3) with all coefficients vanishing.  The definition of the
anomalous dimension in (1.2) then gives (1.4), in particular the order-$g^4$
coefficient vanishes.  This is compatible with and extends the archived three-loop
result $Z_\phi=1+O(g^4)$. $\square$

### Proof of Theorem 2 (boundary $s=1$)

At $s=1$, $0<s<1$ fails precisely because $-s=-1$ is a nonpositive integer.  For a
2-point graph with $V$ vertices, (2.1) gives
\[
\Gamma(-s+V\varepsilon)=\Gamma(-1+V\varepsilon)
=-\frac{1}{V\varepsilon}+O(1),
\tag{3.2}
\]
so the overall-scale integral now has a simple pole and produces a genuine local
counterterm.

For the explicit two-loop value, take $V=2$: the sunset self-energy at $s=1$,
$d=4-2\varepsilon$, is
\[
I_2(P)=(4\pi)^{-d}\Gamma(-1+2\varepsilon)\frac{P^2}{\Gamma(1)^3}
\int_{\Delta_2}\frac{xyz}{(xy+xz+yz)^3}\,dx\,dy\,dz+O(\varepsilon),
\]
and the parameter integral equals $J_0=1/2$ (this is the archived local calibration of
the two-loop report).  Since $\Gamma(-1+2\varepsilon)=-1/(2\varepsilon)+O(1)$,
\[
I_2(P)=-\frac{P^2}{2\varepsilon(4\pi)^4}+O(1).
\]
Using the sunset Wick coefficient $1/6$ in
$\Gamma_B^{(2)}(P)=P^2-\frac{g_B^2}{6}I_2(P)+\cdots$ and (3.1) gives
\[
Z_\phi(\varepsilon,g)
=1-\frac{g^2}{24\,\varepsilon\,(4\pi)^4}+O(g^3,\varepsilon^0g^2),
\]
which is (1.5). $\square$

---

## 4. Remarks on scope, constants, and consistency

1. **Explicit constants.**  The new theorem is an exact structural identity
   $Z_\phi\equiv1$, so no transcendental constant is introduced in its statement.  The
   constants appearing in the check at the boundary are
   \[
   \Gamma(-3/4)=-\frac43\Gamma(1/4),\qquad
   \Gamma(-3/4)\approx-4.834146544,
   \]
   and the local two-loop residue $-1/[24(4\pi)^4]$.  At $s=3/4$ the two-loop sunset
   finite value imported from the archived report is
   $I_2(P)/P^{3/2}\to-1/(15\pi^3)$; the three-loop cancellation imported from the
   archived report is
   \[
   \frac{R_{3/4}}4+2\hat z_{1,3/4}\Bigl(-\frac{B_{3/4}(0)}6\Bigr)=0,
   \qquad
   R_{3/4}=-\frac{1}{30\pi^5},\quad
   B_{3/4}(0)=-\frac{1}{15\pi^3}.
   \]
   We do not re-prove those archived identities; they are special cases of the
   present structural mechanism.
2. **Four-loop topology illustration.**  For $V=4$ there are six connected 1PI
   2-point topologies without tadpoles: two have both external legs on the same vertex
   and are scaleless (they vanish identically in dimensional regularization); the other
   four all contain proper divergent subgraphs (a fish and/or a two-loop 4-point
   subgraph).  None is primitive of overall logarithmic type, in agreement with Lemma 1.
   `verify.py` enumerates these topologies explicitly.
3. **What is not claimed.**  We do not compute the quartic beta coefficient
   $b_3$ (the three-loop four-point primitive period/kite integrals are not evaluated
   here), nor any nonperturbative or constructive statement, nor rotation invariance of
   subsequential limits.  The theorem is a statement about the formal massless MS
   perturbative expansion with fixed $0<s<1$.  The theorem does not claim that the
   finite renormalized amplitudes are independent of $s$ or small as $s\to1^-$; indeed
   $\Gamma(-s)$ diverges as $s\to1^-$, which is the boundary phenomenon of Theorem 2.
4. **Relation to prior material.**  The archived reports established: one-loop fish and
   $\beta_1$; two-loop $Z_g$ and $\beta_2$; two-loop finiteness of the sunset and no
   $g^2$ field renormalization; three-loop cancellation $Z_\phi=1+O(g^4)$ at general
   $0<s<1$; and the local $s=1$ consistency check.  This report does not re-derive those
   results; it proves the all-orders statement behind them, and hence settles the
   previously open four-loop field anomalous dimension at $s=3/4$.

---

## 5. Verification

`verify.py` is deterministic (Python 3 with mpmath; no randomness, no network) and
checks:

1. The symbolic power-counting identities (2.1) and (2.2) for $V=1,\dots,8$ using
   sympy, in particular that the 2-point overall Gamma argument is $-s+V\varepsilon$
   and the 4-point one is $(V-1)\varepsilon$.
2. For $s=3/4$ and $V=1,\dots,12$: $\Gamma(-3/4+V\varepsilon)$ is holomorphic at
   $\varepsilon=0$, with finite value $\Gamma(-3/4)$; direct mpmath evaluation at
   small $\varepsilon$ and derivative checks confirm the absence of a pole.  The
   local endpoint $s=1$ is checked to have residue $-1/V$ in $\Gamma(-1+V\varepsilon)$.
3. The 4-point overall pole residue $1/(V-1)$ of $\Gamma(\varepsilon(V-1))$ for
   $V=2,\dots,8$.
4. Explicit enumeration of connected 1PI 2-point multigraph topologies without
   tadpoles for $V=2,3,4$: counts $1,2,6$; verification that the $V=3$ Wick
   coefficients are $1/12$ and $1/4$ (archived values), that the $V=4$ coefficients sum
   to $7/8$ over the six topologies (the remaining $1/8$ being tadpole graphs), that
   two of the six are scaleless same-vertex graphs, and that every remaining $V=4$
   topology has a proper divergent subgraph (no primitive logarithmic 2-point topology).
5. The closed-form two-loop sunset coefficient at $s=3/4$,
   $B_{3/4}(0)=(4\pi)^{-3}\Gamma(-3/4)/\Gamma(9/4)=-1/(15\pi^3)$, via mpmath, and the
   archived three-loop cancellation identity numerically.
6. The formal-series consequence: if $Z_\phi=1$ identically, then
   $\partial_g\log Z_\phi=0$ and $\gamma_\phi=0$ to all orders.

The saved output `verify_output.txt` ends with `ALL CHECKS PASSED`.
