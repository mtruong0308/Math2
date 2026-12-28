# Residues of a rational function on a circle

Three theorems of the residue theorem, machine-checked in Lean 4 against Mathlib, with the
background needed to read them and an account of how they fit into Mathlib.

## 1. Introduction

Let $p,q\in\mathbb{C}[X]$ and consider $f(z)=p(z)/q(z)$. Off the roots of $q$ this is a quotient of
polynomials and therefore analytic; at a root $a$ of $q$ it has a pole, and if $q'(a)\neq0$ that pole
is **simple**, meaning $f$ behaves like $c/(z-a)$ near $a$ for a single constant $c$ — the
**residue** of $f$ at $a$. The residue theorem computes the integral of $f$ over a closed contour as
$2\pi i$ times the sum of the residues of the poles inside, and for a simple pole the residue has a
closed form:

$$\operatorname{Res}_{a}\frac{p}{q}=\frac{p(a)}{q'(a)} .$$

So for a circle $C(c,R)=\{z\in\mathbb{C}:|z-c|=R\}$ enclosing the roots $a_1,\dots,a_m$ of $q$ and
no others,

$$\oint_{C(c,R)}\frac{p(z)}{q(z)}\,dz \;=\; 2\pi i\sum_{j=1}^{m}\frac{p(a_j)}{q'(a_j)} .$$

That is the content of this note, made precise in three statements and proved in Lean.

**Why rational functions, and why a circle.** Three reasons, in order of how much they matter here.

1. *The proof needs no meromorphic function theory.* Factoring out one linear factor at a time turns
   $p/q$ into a sum of terms $c/(\cdot-a)$, and each of those is evaluated by Cauchy's integral
   formula on a disc. No divisors, no argument principle, no winding number, no branch of the
   logarithm. Mathlib has Cauchy's formula and has no residue theorem in any form, so the
   rational-function case is the one that a small amount of algebra can actually reach — and, as
   §7 argues, it is also the case that most concrete uses want.
2. *The algebra is where the content is.* The statement is about $q'(a)$, while the proof naturally
   produces the value of the cofactor $r=q/(X-a)$ at $a$. Identifying the two is a two-line product
   rule, and it is the one place where a careless proof would go wrong.
3. *The hypotheses are exactly the ones that make the statement true*, and finding the right
   hypothesis set (in particular, that the roots must be split sharply between the open disc and the
   complement of the closed one) is part of the work.

**What is, and is not, new.** All three theorems are classical consequences of Cauchy's formula;
none of them is new mathematics. What is new is that they are machine-checked, and that Mathlib
contains no residue theorem at all (§7.1). The formalisation is
`.ultramath/smxi873ch/m4/ResidueCircle.lean`, 359 lines, compiled in about 2.5 s, with no `sorry`, no
`admit` and no new `axiom`; `#print axioms` on all three theorems gives exactly
`[propext, Classical.choice, Quot.sound]`.

**How the note is organised.** Section 2 states the three theorems twice, once as mathematics and
once as Lean. Section 3 supplies the background (Cauchy's formula, simple roots, residues, and the
cofactor identity), sections 4 and 5 give the proofs, and section 6 says what is *not* covered.
Section 7 is about Mathlib: what is there, where this material would go, what it would unlock, and
what has to change before it could be contributed. Section 8 records where the file came from and
how to check it.

## 2. The three theorems

Throughout, $D(c,R)=\{z:|z-c|<R\}$ is the open disc, $\overline{D(c,R)}$ its closure, and
$C(c,R)$ the circle bounding them. `roots(q)` is the multiset of roots of $q$; for a squarefree $q$
no root repeats, so the multiset may be read as a set.

In the Lean displays below the contour integral $\oint_{C(c,R)}$ is written out as
`circleIntegral (fun z => ...) c R`, because `circleIntegral` is the Mathlib name for it; the two
notations denote the same object.

### 2.1 Theorem A — one simple pole inside

**Mathematically.** Let $q\in\mathbb{C}[X]$ and let $a$ be a simple root of $q$ lying strictly inside
$C(c,R)$. Suppose every other root of $q$ lies outside the closed disc. Then for every
$p\in\mathbb{C}[X]$,

$$\oint_{C(c,R)}\frac{p(z)}{q(z)}\,dz \;=\; 2\pi i\,\frac{p(a)}{q'(a)} .$$

**In Lean.**

```lean
theorem ResidueCircle.circleIntegral_rat_eq_residue (p q : ℂ[X]) {c a : ℂ} {R : ℝ}
    (hR : 0 < R) (hroot : q.IsRoot a) (hsimple : q.derivative.eval a ≠ 0)
    (hins : a ∈ ball c R)
    (hout : ∀ b : ℂ, q.IsRoot b → b ≠ a → b ∉ closedBall c R) :
    circleIntegral (fun z => p.eval z / q.eval z) c R
      = 2 * (Real.pi : ℂ) * I * (p.eval a / q.derivative.eval a)
```

The five hypotheses are, in order: positive radius; $a$ is a root; $a$ is a simple root
($q'(a)\neq0$); $a$ is inside; and every *other* root is outside the closed disc. Note that `hins`
and `hout` together already force $a$ to be the unique root in the closed disc — `hout` excludes the
others, and `hins` places $a$ strictly inside.

### 2.2 Theorem B — no pole inside

**Mathematically.** If $q$ has no root in the closed disc $\overline{D(c,R)}$, then for every
$p\in\mathbb{C}[X]$,

$$\oint_{C(c,R)}\frac{p(z)}{q(z)}\,dz \;=\; 0 .$$

**In Lean.**

```lean
theorem ResidueCircle.circleIntegral_rat_eq_zero (p q : ℂ[X]) {c : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hout : ∀ b : ℂ, q.IsRoot b → b ∉ closedBall c R) :
    circleIntegral (fun z => p.eval z / q.eval z) c R = 0
```

This one tolerates $R=0$: with $R=0$ the circle is a point and the integral vanishes vacuously, and
the proof reduces to Cauchy's theorem on a disc of radius $0$, so `0 ≤ R` is the sharp hypothesis.
Theorem A needs `0 < R` because it needs an open disc to apply Cauchy's formula in.

### 2.3 Theorem C — the sum form

**Mathematically.** Let $q\neq0$ be a polynomial all of whose roots are simple, and suppose no root
of $q$ lies on $C(c,R)$ — that is, every root is either in the open disc or outside the closed one.
Then for every $p\in\mathbb{C}[X]$,

$$\oint_{C(c,R)}\frac{p(z)}{q(z)}\,dz \;=\; 2\pi i\!\!\sum_{b\,\in\,\mathrm{roots}(q),\; b\in D(c,R)}\!\!\frac{p(b)}{q'(b)} .$$

**In Lean.**

```lean
theorem ResidueCircle.circleIntegral_rat_eq_residue_sum {c : ℂ} {R : ℝ} (hR : 0 ≤ R) :
    ∀ (n : ℕ) (p : ℂ[X]) (q : ℂ[X]), q.natDegree ≤ n → q ≠ 0 →
      (∀ b : ℂ, q.IsRoot b → b ∈ ball c R ∨ b ∉ closedBall c R) →
      (∀ b : ℂ, q.IsRoot b → q.derivative.eval b ≠ 0) →
      circleIntegral (fun z => p.eval z / q.eval z) c R
        = 2 * (Real.pi : ℂ) * I *
            ∑ b ∈ q.roots.toFinset.filter (fun b => b ∈ ball c R),
              p.eval b / q.derivative.eval b
```

The `∀ n, q.natDegree ≤ n →` prefix is the **induction parameter of the proof, not a mathematical
hypothesis**: every $q$ satisfies it at $n=\deg q$, so the statement is just "for every $q$". The
unencumbered form follows by instantiating at $n=\deg q$; it compiles as stated:

```lean
theorem ResidueCircle.circleIntegral_rat_eq_residue_sum' {c : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (p q : ℂ[X]) (hq : q ≠ 0)
    (hd : ∀ b : ℂ, q.IsRoot b → b ∈ ball c R ∨ b ∉ closedBall c R)
    (hs : ∀ b : ℂ, q.IsRoot b → q.derivative.eval b ≠ 0) :
    circleIntegral (fun z => p.eval z / q.eval z) c R
      = 2 * (Real.pi : ℂ) * I *
          ∑ b ∈ q.roots.toFinset.filter (fun b => b ∈ ball c R),
            p.eval b / q.derivative.eval b
```

**How the three relate.** Theorem C is the general statement; B is the case where the sum is empty
(no root inside, where $q$'s polynomial part integrates to zero), and A is the case of exactly one
term. The proof of C is an induction whose base case is B and whose step applies A to peel off one
root; so the logical order is A, B $\Rightarrow$ C, even though C is the theorem to remember.

## 3. Background

### 3.1 Cauchy's formula on a disc

For $u$ continuous on the closed disc and complex differentiable on the open disc, and $a$ in the
open disc,

$$\frac{1}{2\pi i}\oint_{C(c,R)}\frac{u(z)}{z-a}\,dz \;=\; u(a).$$

This is Mathlib's `circleIntegral_sub_inv_smul_of_differentiable_on_off_countable` (whose proof
uses the equivalent `two_pi_I_inv_smul` restatement). It is the only analytic input to all three
theorems. With $u\equiv1$ it gives the case used everywhere below:

$$\oint_{C(c,R)}\frac{dz}{z-a}=2\pi i,\qquad a\in D(c,R).$$

Nothing about meromorphic functions, divisors, or the argument principle enters. That is why the
proofs are algebraic: the only non-algebraic step is this formula.

### 3.2 Polynomials, roots, and what "simple" buys

For $q\in\mathbb{C}[X]$ and $a\in\mathbb{C}$, call $a$ a **root** when $q(a)=0$; a root is
**simple** when $q'(a)\neq0$, and $q$ is **squarefree** when all its roots are simple. Over
$\mathbb{C}$ every nonconstant polynomial splits into linear factors, so for a root $a$ there is
$r\in\mathbb{C}[X]$ with

$$q=(X-a)\,r .$$

Simplicity says exactly that $r(a)\neq0$: the root is not repeated, so the cofactor does not vanish
there. In Lean the factorisation is `Polynomial.dvd_iff_isRoot`, and the multiset of roots is
`Polynomial.roots`, with `Polynomial.mem_roots` converting membership into being a root.

### 3.3 The residue at a simple pole is $p(a)/q'(a)$

If $q=(X-a)r$ and $r(a)\neq0$, then near $a$

$$\frac{p(z)}{q(z)}=\frac{p(z)}{(z-a)\,r(z)}=\frac{1}{z-a}\cdot\frac{p(z)}{r(z)}
=\frac{1}{z-a}\left(\frac{p(a)}{r(a)}+O(z-a)\right),$$

so the coefficient of $(z-a)^{-1}$ — the residue — is $p(a)/r(a)$. To identify $r(a)$ with $q'(a)$
one uses the product rule; that identity is the next subsection and it is the one place where the
formalisation does real work rather than quoting.

### 3.4 The cofactor identity $r(a)=q'(a)$

**Lemma.** If $q=(X-a)r$ then $r(a)=q'(a)$.

*Proof.* Differentiate $q=(X-a)r$. Since $(X-a)'=1$,

$$q'=r+(X-a)r',$$

and evaluating at $a$ kills the second term. $\square$

In Lean this is `ResidueCircle.eval_cofactor_eq_derivative`, and its consequence
`eval_cofactor_ne_zero` — a simple root has a nonvanishing cofactor — is what lets the cofactor be
inverted on the disc. Two lines of algebra, and without them the theorem is not provable: the
statement of Theorem A is about $q'(a)$, while the proof naturally produces $r(a)$.

## 4. Proof of Theorem A

1. **Factor.** $q(a)=0$ gives $q=(X-a)r$ by `Polynomial.dvd_iff_isRoot`, and $r(a)=q'(a)\neq0$ by
   §3.4.
2. **The cofactor is zero-free on the closed disc.** If $r(b)=0$ then $q(b)=0$, so $b$ is a root of
   $q$; and $b\neq a$ because $r(a)\neq0$. By hypothesis such a $b$ is outside the closed disc.
   Hence $r$ has no zero on the closed disc.
3. **Divide.** Put $u=p/r$. Then $u$ is continuous on the closed disc and differentiable inside it,
   being a quotient of polynomials whose denominator does not vanish there. On the circle
   $p(z)/q(z)=(z-a)^{-1}u(z)$, since $q(z)=(z-a)r(z)$ and both factors are nonzero on $|z-c|=R$
   (the second by step 2, the first because $a$ is strictly inside).
4. **Integrate.** Cauchy's formula at $a$ gives
   $\oint(z-a)^{-1}u(z)\,dz=2\pi i\,u(a)$, and $u(a)=p(a)/r(a)=p(a)/q'(a)$.

That is the whole proof. Note what is *not* used: no meromorphic factorisation, no divisor, no
argument principle, no winding number, no branch of the logarithm. A rational function is simple
enough that factoring out one linear factor reduces the integral to Cauchy's formula.

## 5. Proof of Theorem C

Induct on $n\ge\deg q$.

*Base.* $q$ is a nonzero constant, so it has no roots at all; $p/q$ is a polynomial, hence entire,
and $\oint p/q=0$; the sum on the right is empty. This is Theorem B.

*Step.* If $q$ has no root in the open disc, apply Theorem B and note the sum is empty. Otherwise
choose a root $a$ inside and write $q=(X-a)r$, with $r(a)=q'(a)\neq0$ by §3.4. Put
$$c_0=\frac{p(a)}{q'(a)}.$$
The polynomial $p-c_0r$ vanishes at $a$ (that is the definition of $c_0$, using $r(a)=q'(a)$), so
$p_1:=(p-c_0r)/(X-a)$ is a polynomial and

$$p = c_0\,r + (X-a)\,p_1 .$$

Dividing by $q=(X-a)r$ gives, off $a$,

$$\frac{p(z)}{q(z)}=\frac{c_0}{z-a}+\frac{p_1(z)}{r(z)} .$$

Now integrate over the circle. The first term contributes $c_0\cdot2\pi i$ by §3.1; the second is
Theorem C for the pair $(p_1,r)$, whose degree is smaller, and the induction hypothesis applies
because the roots of $r$ are roots of $q$ different from $a$, hence still split between the open and
the outside of the closed disc and still simple. On the sum side, the roots of $q$ inside the circle
are $a$ together with those of $r$, and for the latter

$$\frac{p_1(b)}{r'(b)}=\frac{p(b)}{q'(b)}$$

— this is the bookkeeping the induction needs. It follows from the same two identities evaluated at
$b$: from $p=c_0r+(X-a)p_1$ and $r(b)=0$ we get $p(b)=(b-a)p_1(b)$, and from
$q=(X-a)r$ differentiated at $b$ we get $q'(b)=(b-a)r'(b)$ (the product rule again, now with $b\neq a$
so that the derivative of the first factor is $1$ rather than $0$). Divide.

## 6. What these theorems do and do not cover

**Covered.** Rational functions on a circle, all poles simple, no pole on the contour. This includes
the case that arises in practice when a polynomial has been factored completely and the zeros of the
denominator are known individually.

**Not covered.**

* **Higher-order poles.** If $q$ has a multiple root at $a$, the residue is not $p(a)/q'(a)$ and the
  argument above gives nothing; one needs the $(m-1)$-th Taylor coefficient of $p/r$ instead.
* **Meromorphic functions that are not rational.** Nothing here applies to $\zeta$, or to any
  function given by a series rather than by a polynomial quotient.
* **Contours other than circles.** Theorems A–C are stated for $C(c,R)$; the rectangle case needs a
  different integral identity (that is item 2 of §8 of the Hurwitz-zeta note, and is open there).
* **Poles on the contour.** Excluded by hypothesis; the integral is then improper and the theorems
  say nothing.

**Mathematically**, all three are classical consequences of Cauchy's formula. Nothing here is new
mathematics; what is new is that these statements are machine-checked.

## 7. How these theorems fit into Mathlib

### 7.1 What Mathlib has, and what it does not

A search of `/opt/mathlib` for `residue` returns only algebra: `IsLocalRing.ResidueField`, scheme
residue fields, `ZMod` residues, modular residue classes. There is **no analytic residue**: no
`Residue` definition for a meromorphic function, no residue theorem, and — as the companion note
records — no argument principle either. `Mathlib/Analysis/Complex/` has no file with `Residue` in its
name.

What Mathlib does have, and what these three theorems are built on:

* `circleIntegral` and its API, in `MeasureTheory/Integral/CircleIntegral.lean`, including
  `integral_sub_inv_of_mem_ball` (l. 729);
* Cauchy's formula and Cauchy's theorem on a disc, in `CauchyIntegral.lean`:
  `circleIntegral_eq_zero_of_differentiable_on_off_countable` (l. 440), and the
  `two_pi_I_inv_smul` form of the formula (l. 496);
* the polynomial API: `Polynomial.dvd_iff_isRoot`, `Polynomial.mem_roots`, `Polynomial.roots`,
  `Polynomial.natDegree_mul`, `Polynomial.natDegree_X_sub_C`, `Polynomial.eq_C_of_natDegree_eq_zero`,
  `Polynomial.continuous`, `Polynomial.differentiable`;
* Lagrange interpolation in a general basis, `Mathlib/LinearAlgebra/Lagrange.lean`, with
  `Lagrange.eq_interpolate_of_eval_eq`.

So the theorems here fill a genuine hole, but a deliberately narrow one: rational functions, simple
poles, a circle.

### 7.2 Where the material would live

Closest by subject matter is `Mathlib/Analysis/Complex/Polynomial/`, which currently holds `Basic`,
`GaussLucas` and `UnitTrinomial` — analysis of complex polynomials. A file
`Analysis/Complex/Polynomial/Residue.lean` would sit there naturally, importing
`MeasureTheory/Integral/CircleIntegral`, `Analysis/Complex/CauchyIntegral` and
`Algebra/Polynomial/{Div,Roots,FieldDivision}`.

The alternative is `Analysis/Complex/CauchyIntegral.lean` itself, since the whole development is a
corollary of Cauchy's formula; but that file is already 775 lines and is about the formula, not
about residues, so a separate file is the better fit.

One exception is worth separating. The cofactor identity `r(a) = q'(a)` for `q = (X - a) * r`
(§3.4) is a statement about polynomials with no analysis in it, and in an upstream setting it
belongs with the polynomial API — something like `Polynomial.eval_div_X_sub_C` — not in an analysis
file. It is also more general than needed here: it holds for `q = (X - a) * r + c` and for
`q = (X - a) * r` over any commutative ring.

### 7.3 What the theorems would let Mathlib do

* **Evaluate concrete integrals.** The classical exercise — compute $\oint p/q$ over a circle by
  locating the roots of $q$ — becomes a `rw` once the roots are known. This is what Theorem C is
  for, and it is why the sum form rather than the single-pole form is the statement to have.
* **Partial fractions.** The identity used in the induction, $p = c_0r + (X-a)p_1$ with
  $c_0=p(a)/q'(a)$, is exactly one step of the decomposition
  $$\frac{p}{q} = \text{polynomial} + \sum_{a}\frac{p(a)/q'(a)}{X-a}$$
  for squarefree $q$. Mathlib has Lagrange interpolation, and the two bases — $\{q/(X-a)\}_{a}$ and
  the Lagrange basis $\{\prod_{b\neq a}(X-b)/(a-b)\}_{a}$ — differ only by the scalar $q$'s leading
  coefficient and the normalising constants $\prod_{b\neq a}(a-b)$, but the change of basis is not in
  Mathlib in this shape. The induction of §5 is a proof of it; extracting it as a
  `Polynomial.partialFraction` lemma would be a small, self-contained addition, and would give the
  integral formula as an immediate corollary rather than the other way round.
* **A stepping stone.** Replace $p/q$ by a general meromorphic $f$ and the same three moves —
  factor out a linear factor, apply Cauchy to the cofactor, sum over the divisor — produce the
  argument principle. This project formalised that general case separately
  (`results/hurwitz_zeros_argp.lean`), and the rational-function theorems here are the smallest
  instance of the same pattern. A Mathlib development of residues would most naturally go in that
  order: the general theorem, with these as corollaries.

That last point is also the main review risk, and it should be said plainly: a Mathlib maintainer
could reasonably reply that a residue theorem only for rational functions is subsumed by the general
one and should be proved *as a corollary* rather than developed on its own. The counter-argument is
that the rational case needs no meromorphic machinery, so it can land years earlier — but it is a
real argument to have, not a settled matter.

### 7.4 What must change before this could be contributed

Concretely, in the order a reviewer would raise them:

1. **Header and module docstring.** The file has an informal docstring and no copyright/authors
   block. Mathlib files begin with `Copyright (c) …`, `Released under Apache 2.0 license as described
   in the file LICENSE.`, `Authors: …`, and a `module` docstring with `## Main results` and
   `## References` sections.
2. **The induction parameter.** Export `circleIntegral_rat_eq_residue_sum'` (stated in §2.3, and
   checked to compile) as the public theorem and demote the `∀ n, natDegree ≤ n` version to a
   private lemma, or restate the induction with `Nat.strongRecOn` on `q.natDegree`.
3. **Names.** `circleIntegral_rat_eq_residue` reads as a name about `circleIntegral` but is not in
   that namespace. Mathlib convention would either move these into `namespace circleIntegral` or name
   them by conclusion, e.g. `circleIntegral_div_eq_residue_sum`.
4. **The cofactor lemma's home.** As in §7.2, `eval_cofactor_eq_derivative` should move to the
   polynomial API under a `Polynomial.` name.
5. **Generality review.** Whether the `q.IsRoot` hypotheses should be `q.eval a = 0`, whether the sum
   should range over `q.roots.toFinset` or an arbitrary `Finset` supplied by the caller, and whether
   the theorems should be stated for `ℂ` only (they must, as the integral lives there).
6. **Style.** `field_simp; ring` blocks, `simp only` discipline, no `push_neg` deprecation warnings
   (the file currently emits one), and a pass of `lake exe lint`.

### 7.5 The route in

Mathlib's own contribution guide describes the process: fork, branch, pull request against `master`,
CI must pass, and `master` must compile with no `sorry`s. PRs are labelled `awaiting-author` while
changes are requested and `maintainer-merge` once a reviewer considers them ready; a bot then merges
from a queue. Small self-contained PRs are strongly preferred over large ones, and the queue is
long — the guide mentions close to 2000 open PRs — so review takes weeks, not days.

Two points from that guide bear directly on this file and should not be glossed over. First, it
requires that use of AI tools be disclosed in the PR description, saying which tools and how. Second,
it states that as of March 2026 AI-written code generally does not yet meet Mathlib's bar on
generality, integration and maintainability, and that a contributor must be able to vouch for and
understand every line submitted. These theorems were produced by AI members of an Ultramath run.
Any upstream PR would therefore have to say so, and would need a person who has read the proofs and
will own them.

Given that, the realistic options are: (a) treat the file as a reference development in this
repository and point a future human-authored PR at it; or (b) fold the results into a broader
development of the residue theorem and the argument principle, where they appear as corollaries of a
statement Mathlib would want on its own terms. What is *not* realistic is submitting the file as it
stands.

## 8. Where this came from, and how to check it

The file is `.ultramath/smxi873ch/m4/ResidueCircle.lean`, written by member m4 of the Ultramath run
`smxi873ch` as direction d7, after its main direction (the rectangle argument principle, §8.1–8.2 of
`hurwitz_zeros_stability.md`) was closed unsolved. It is **not used anywhere** in the Hurwitz-zeta
certificate: the count of §4 of that note rests on Rouché, not on residues, and the circle argument
principle of `results/hurwitz_zeros_argp.lean` uses Cauchy's formula directly rather than a residue
theorem.

To reproduce:

```
cd .ultramath/smxi873ch/m4 && time lean ResidueCircle.lean    # ~2.5 s warm, exit 0
```

Lean 4.33.1, Mathlib under `/opt/mathlib`. A `sorry` scan of the file returns zero matches, and the
three `#print axioms` lines at the end of the file read `[propext, Classical.choice, Quot.sound]`.
The unencumbered form `circleIntegral_rat_eq_residue_sum'` of §2.3 was checked to compile by
appending it to a copy of the file; it is not in the file on disk.

The absence claims of §7.1 were checked against the Mathlib source in `/opt/mathlib` by name and
location search. The statements about the contribution process in §7.5 come from Mathlib's
contributing page, read on the date of this note; that page changes, so check it before relying on
the details.
