# Determinacy of admissible zero multisets by complex affine-ray moments, with a sharp slope threshold at $a=2$

**Member:** m3, swarm `smy58ipnt`  
**Status:** self-contained unconditional theorem and explicit counterexample on the abstract class of admissible symmetric zero multisets of archived Part II. The Riemann Hypothesis is neither asserted nor disproved and is not used as a hypothesis. No constructed model is claimed to be the zero set of the Riemann $\xi$-function.

---

## 0. Setup and the precise question

We use the definitions of archived `smy3fiw8o/m2` (Part II of the findings volume). A multiset $\mathcal Z\subset\{z\in\mathbb C:0<\Re z<1\}$ is **admissible** if:

- (A1) $\mathcal Z$ is invariant under $z\mapsto\bar z$ and under $z\mapsto 1-z$;
- (A2) $\mathcal Z$ has no finite accumulation point and $\inf_{z\in\mathcal Z}|z|>0$;
- (A3) $N_{\mathcal Z}(R):=\#\{z\in\mathcal Z:|z|\le R\}=O(R\log R)$ as $R\to\infty$.

Here and below multisets are counted with multiplicity, and the empty multiset is allowed. For $\Re w>1$ the **complex fractional moment** is
$$
F_{\mathcal Z}(w):=\sum_{\rho\in\mathcal Z}\rho^{-w},
\qquad
\rho^{-w}:=\exp(-w\Log\rho),
$$
with the principal logarithm $\Log\rho=\log|\rho|+i\arg\rho$, $\arg\rho\in(-\pi/2,\pi/2)$; the series converges absolutely on $\Re w>1$ (archived Theorem 2.1, and (0.3) below for general admissible multisets). Archived Theorem 4.5 proves that the whole function $F_{\mathcal Z}(w)$ on $\Re w>1$ determines $\mathcal Z$. Archived `smy578f5e/m3` Theorem 2 reduces the determining set to any cofinite tail of the positive integers. Archived `smy55x32g/m7` proves that no finite list of complex moments determines an admissible model.

The open point addressed here is the structure of **infinite incomplete exponent sets** of the form of a complex affine ray
$$
w_n=b+an,\qquad n\ge N_0,
\tag{0.1}
$$
with real slope $a>0$, complex shift $b\in\mathbb C$, and $N_0\in\mathbb Z_{\ge1}$ such that $\Re(b+aN_0)>1$ (so all sample moments exist). The integer tail of archived `smy578f5e/m3` Theorem 2 is the special case $a=1$, $b=0$, $N_0=M\ge2$.

The answers below are complete for this family: uniqueness holds for every $0<a\le2$ and every complex shift $b$, and fails for every $a>2$ (Theorem 2). The threshold $a=2$ is sharp.

Throughout, write $r_0:=r_0(\mathcal Z):=\inf_{\rho\in\mathcal Z}|\rho|>0$ (attained when nonempty by (A2)).

### 0.1 Elementary consequence of admissibility

For every $s>1$,
$$
\sum_{\rho\in\mathcal Z}|\rho|^{-s}<\infty.
\tag{0.2}
$$
Indeed, since $N_{\mathcal Z}(R)=O(R\log R)$ and $\mathcal Z$ is locally finite, Stieltjes integration gives
$\sum_\rho|\rho|^{-s}=s\int_{r_0}^\infty R^{-s-1}N_{\mathcal Z}(R)\,dR=s\int_{r_0}^\infty O(R^{-s}\log R)\,dR<\infty$.
Consequently, for every complex $w$ with $\Re w>1$ the series $F_{\mathcal Z}(w)$ converges absolutely and defines a holomorphic function on $\{\Re w>1\}$; in particular every sample in (0.1) is well defined.

---

## 1. Main results

### Theorem 1 (complex affine-ray determinacy for slopes $0<a\le2$)

Let $\mathcal Z_1,\mathcal Z_2$ be two multisets in the open strip $\{0<\Re z<1\}$ satisfying (A2)–(A3) (possibly empty; no symmetry (A1) is needed for this statement). Let $0<a\le2$, $b\in\mathbb C$, and $N_0\in\mathbb Z_{\ge1}$ satisfy
$$
\Re(b+aN_0)>1.
\tag{1.1}
$$
If
$$
F_{\mathcal Z_1}(b+an)=F_{\mathcal Z_2}(b+an)
\qquad\text{for every integer }n\ge N_0,
\tag{1.2}
$$
then $\mathcal Z_1=\mathcal Z_2$ as multisets.

More precisely, for each $\mathcal Z$ in this class the ray-moment sequence has the meromorphic generating function (with $G_\varnothing\equiv0$ when $\mathcal Z=\varnothing$)
$$
G_{\mathcal Z}(t)
:=\sum_{n=N_0}^{\infty}F_{\mathcal Z}(b+an)\,t^{\,n-N_0}
=\sum_{\rho\in\mathcal Z}\frac{\rho^{-(b+aN_0)}}{1-t\rho^{-a}}
\qquad\bigl(|t|<r_0(\mathcal Z)^a\bigr),
\tag{1.3}
$$
which extends meromorphically to all of $\mathbb C$. Its pole set is exactly
$$
P_{\mathcal Z}:=\{\rho^a:\rho\in\mathcal Z\},
\tag{1.4}
$$
a locally finite subset of $\mathbb C\setminus\{0\}$, and if $m_\rho$ denotes the multiplicity of $\rho$ in $\mathcal Z$ then the simple pole at $t=\rho^a$ has residue
$$
\operatorname*{Res}_{t=\rho^a}G_{\mathcal Z}(t)
=-m_\rho\,\rho^{-(b+a(N_0-1))}\ne0.
\tag{1.5}
$$
For $0<a\le2$ the map $\rho\mapsto\rho^a$ is injective on the strip, so the pole locations and residues in (1.4)–(1.5) determine $\mathcal Z$ completely.

### Corollary 1.1 (cofinite integer moments and their complex shifts)

Taking $a=1$, $b=0$, $N_0=M\ge2$ in Theorem 1 recovers archived `smy578f5e/m3` Theorem 2 (cofinite integer moments determine an admissible model) by an independent meromorphic-generating-function proof. The new content is that the exponent set may be any complex affine ray
$\{b+an:n\ge N_0\}$ with complex shift $b$ and any real slope $0<a\le2$. In particular, for every admissible $\mathcal Z$ and every such ray, the single-variable meromorphic function $G_{\mathcal Z}$ in (1.3) is an exact interpolant of all ray moments.

### Theorem 2 (sharp failure for every slope $a>2$)

Let $a>2$ and put
$$
\theta:=\frac{\pi}{a}\in\left(0,\frac{\pi}{2}\right),\qquad
\gamma:=\frac12\tan\theta,\qquad
\rho_a:=\frac12+i\gamma,\qquad b:=\frac a2.
\tag{1.6}
$$
Then:

1. $\rho_a$ lies in the open strip, $0<\Re\rho_a=\frac12<1$, and $1-\rho_a=\bar\rho_a$, so the two-element multiset $\{\rho_a,\bar\rho_a\}$ is admissible (finite, symmetric).
2. For every integer $n\ge1$,
   $$
   F_{\{\rho_a,\bar\rho_a\}}(b+an)
   =2\,|\rho_a|^{-(b+an)}\cos\!\bigl(\theta(b+an)\bigr)=0.
   \tag{1.7}
   $$
   Hence the two distinct models
   $$
   \mathcal Z_1:=\varnothing,\qquad
   \mathcal Z_2:=\{\rho_a,\bar\rho_a\}
   \tag{1.8}
   $$
   have identical moments $F_{\mathcal Z_1}(b+an)=F_{\mathcal Z_2}(b+an)=0$ for all $n\ge1$, with $\Re(b+an)>1$.
3. Both models can be taken nonempty: for any finite admissible multiset $B$ disjoint from $\{\rho_a,\bar\rho_a\}$, the distinct models
   $$
   \mathcal Z_1':=B,\qquad \mathcal Z_2':=B\uplus\{\rho_a,\bar\rho_a\}
   \tag{1.9}
   $$
   have identical moments on the entire ray $\{b+an:n\ge1\}$.
4. The failure comes from an exact collision of complex powers: with $r:=|\rho_a|$ and $\arg\rho_a=\theta$,
   $$
   \rho_a^a=\bar\rho_a^{\,a}=-r^a,
   \qquad
   \rho_a^{-b}+\bar\rho_a^{-b}=2r^{-b}\cos(b\theta)=0,
   \tag{1.10}
   $$
   so the conjugate pair contributes a single pole at $t=-r^a$ with cancelling residue.

Consequently the restriction $a\le2$ in Theorem 1 is sharp: no uniqueness statement of this form can hold for any slope $a>2$.

---

## 2. Proof of Theorem 1

### 2.1 Injectivity of the $a$-th power map on the strip

**Lemma 2.1.** Let $0<a\le2$. The map $\rho\mapsto\rho^a:=\exp(a\Log\rho)$ is injective on $S:=\{z\in\mathbb C:0<\Re z<1\}$.

*Proof.* Write $\rho=re^{i\theta}$ with $r=|\rho|>0$ and $\theta=\arg\rho\in(-\pi/2,\pi/2)$. If $\rho_1^a=\rho_2^a$, then taking moduli gives $r_1^a=r_2^a$, hence $r_1=r_2$. Taking arguments of the exponentials gives $a(\theta_1-\theta_2)=2\pi k$ for some $k\in\mathbb Z$. But $|\theta_1-\theta_2|<\pi$, so
$$
|a(\theta_1-\theta_2)|<a\pi\le2\pi.
$$
Since $2\pi k$ is a multiple of $2\pi$ with strict absolute value $<2\pi$, necessarily $k=0$, so $\theta_1=\theta_2$ and $\rho_1=\rho_2$. $\square$

### 2.2 The meromorphic generating function

Let $\mathcal Z$ satisfy (A2)–(A3), and fix $a,b,N_0$ with (1.1). For a copy of $\rho\in\mathcal Z$ and $n=N_0+k$ ($k\ge0$),
$$
\rho^{-(b+a(N_0+k))}
=\rho^{-(b+aN_0)}\,(\rho^{-a})^k,
$$
because $(\rho^{-a})^k=\exp(-ak\Log\rho)=\rho^{-ak}$. Thus, for $|t|<r_0^a$ we have $|t\rho^{-a}|\le |t|/r_0^a<1$ uniformly in $\rho$, so the geometric expansion converges absolutely and termwise summation gives
$$
\sum_{n=N_0}^{\infty}F_{\mathcal Z}(b+an)\,t^{n-N_0}
=\sum_{\rho\in\mathcal Z}\rho^{-(b+aN_0)}
   \sum_{k=0}^{\infty}\bigl(t\rho^{-a}\bigr)^k
=\sum_{\rho\in\mathcal Z}\frac{\rho^{-(b+aN_0)}}{1-t\rho^{-a}}.
\tag{2.1}
$$
For the left side, absolute convergence of the series in $k$ on $|t|<r_0^a$ follows from
$\sum_\rho|\rho|^{-\Re(b+aN_0)}|t/ \rho^a|^k$ summed geometrically, since $\Re(b+aN_0)>1$ and (0.2) applies. This proves (1.3) on the indicated disc.

Now define
$$
H_{\mathcal Z}(t):=\sum_{\rho\in\mathcal Z}
\frac{\rho^{-(b+aN_0)}}{1-t\rho^{-a}},
\qquad t\in\mathbb C\setminus P_{\mathcal Z},
\tag{2.2}
$$
where $P_{\mathcal Z}=\{\rho^a:\rho\in\mathcal Z\}$.

*Locally finiteness of $P_{\mathcal Z}$.* If $|t|\le R$ and $t=\rho^a$, then $|\rho|=|t|^{1/a}\le R^{1/a}$; by (A2) only finitely many $\rho\in\mathcal Z$ lie in that bounded disc. Thus $P_{\mathcal Z}$ has no finite accumulation point.

*Local uniform absolute convergence off $P_{\mathcal Z}$.* Let $K\subset\mathbb C\setminus P_{\mathcal Z}$ be compact and put $R_K:=\max_{t\in K}|t|$. For every $\rho\in\mathcal Z$ with $|\rho|^a>2R_K$ we have $|t\rho^{-a}|\le R_K/|\rho|^a\le1/2$, hence
$$
\left|\frac{\rho^{-(b+aN_0)}}{1-t\rho^{-a}}\right|
\le 2|\rho|^{-\Re(b+aN_0)}.
\tag{2.3}
$$
Since $\Re(b+aN_0)>1$, the sum of the right-hand side over these $\rho$ converges by (0.2). The remaining $\rho$ with $|\rho|^a\le2R_K$ form a finite set by (A2); for each of them $1-t\rho^{-a}\ne0$ on $K$ because $K\cap P_{\mathcal Z}=\varnothing$, so their finite sum is bounded on $K$. Therefore (2.2) converges uniformly and absolutely on $K$, and $H_{\mathcal Z}$ is holomorphic on $\mathbb C\setminus P_{\mathcal Z}$.

At $t_0=\rho^a$ (a copy of a point $\rho\in\mathcal Z$), rewrite
$$
\frac{\rho^{-(b+aN_0)}}{1-t\rho^{-a}}
=\frac{\rho^{-(b+aN_0)}\,\rho^a}{\rho^a-t}
=-\frac{\rho^{-(b+a(N_0-1))}}{t-\rho^a}
\quad\text{near }t_0,
\tag{2.4}
$$
which shows a simple pole unless there is cancellation with other copies or other points having the same $a$-th power. For $0<a\le2$, Lemma 2.1 says that only copies of the same $\rho$ share the pole $\rho^a$; summing $m_\rho$ identical contributions gives the residue (1.5), which is nonzero. This proves the structural claims in Theorem 1.

### 2.3 Equality on the ray forces equality of models

Suppose (1.2) holds. For $|t|<r_0^a$, (1.3) identifies both $G_{\mathcal Z_1}$ and $G_{\mathcal Z_2}$ with the same power series
$\sum_{k\ge0}F(b+a(N_0+k))\,t^k$. Hence their meromorphic extensions $H_{\mathcal Z_1}$ and $H_{\mathcal Z_2}$ agree on a neighbourhood of $0$. The domain $\mathbb C\setminus(P_{\mathcal Z_1}\cup P_{\mathcal Z_2})$ is connected, so the identity theorem for holomorphic (equivalently meromorphic) functions gives
$H_{\mathcal Z_1}=H_{\mathcal Z_2}$ on $\mathbb C\setminus(P_{\mathcal Z_1}\cup P_{\mathcal Z_2})$.

Therefore the two meromorphic functions have the same pole set and the same residue at each pole. By (1.4)–(1.5), for every $\rho$ in the union of the two multisets,
$-m^{(1)}_\rho\rho^{-(b+a(N_0-1))}=-m^{(2)}_\rho\rho^{-(b+a(N_0-1))}$, where a missing point has multiplicity $0$; the factor $\rho^{-(b+a(N_0-1))}$ is nonzero, so $m^{(1)}_\rho=m^{(2)}_\rho$. Hence $\mathcal Z_1=\mathcal Z_2$ as multisets. This completes the proof of Theorem 1. $\square$

---

## 3. Proof of Theorem 2

Let $a>2$ and define $\theta,\gamma,\rho_a,b$ by (1.6). Since $0<\theta<\pi/2$, we have $\gamma>0$ and
$$
\arg\rho_a=\arctan\frac{\gamma}{1/2}=\arctan(\tan\theta)=\theta,
\qquad
|\rho_a|=\frac{1}{2\cos\theta}=:r>0.
$$
Also $\Re\rho_a=1/2\in(0,1)$ and $1-\rho_a=1/2-i\gamma=\bar\rho_a$, so $\mathcal Z_2=\{\rho_a,\bar\rho_a\}$ is a finite admissible symmetric multiset. The empty set $\mathcal Z_1$ is admissible by definition.

For every integer $n\ge1$, put $w_n:=b+an=\frac a2+an=a(n+\frac12)$. Then $\Re w_n>1$, and $w_n$ is real. Since $\rho_a=re^{i\theta}$ and $\bar\rho_a=re^{-i\theta}$,
$$
F_{\{\rho_a,\bar\rho_a\}}(w_n)
=r^{-w_n}\bigl(e^{-i\theta w_n}+e^{i\theta w_n}\bigr)
=2r^{-w_n}\cos(\theta w_n).
$$
But
$$
\theta w_n=\frac{\pi}{a}\cdot a\left(n+\frac12\right)
=\pi\left(n+\frac12\right)=\frac{(2n+1)\pi}{2},
$$
so $\cos(\theta w_n)=0$. Hence (1.7) holds, and $F_\varnothing(w_n)=0$. This proves assertions 1–2.

For assertion 3, if $B$ is any finite admissible multiset disjoint from $\{\rho_a,\bar\rho_a\}$, adding $B$ to both models shifts both moments by $F_B(w_n)$; since the difference is supported on the pair and vanishes by (1.7), the moments remain equal. Both models are then nonempty and distinct.

For assertion 4, write $\rho_a^a=\exp(a(\log r+i\theta))=r^ae^{ia\theta}$ and $\bar\rho_a^{\,a}=r^ae^{-ia\theta}$. Since $a\theta=\pi$, both equal $r^ae^{\pm i\pi}=-r^a$, proving the first identity in (1.10). Similarly $b=a/2$, so $b\theta=a\theta/2=\pi/2$ and
$\rho_a^{-b}+\bar\rho_a^{-b}=r^{-b}(e^{-ib\theta}+e^{ib\theta})=2r^{-b}\cos(b\theta)=0$,
proving the second identity. In the generating function (1.3) for $\mathcal Z_2$, the two conjugate points generate the same pole $t=\rho_a^a=\bar\rho_a^a=-r^a$ with residues summing to zero, so this pole is removable and the naive simple-pole argument genuinely fails at $a>2$. $\square$

**Remark 3.1 (why the threshold is $a=2$).** Lemma 2.1 uses $|\arg\rho_1-\arg\rho_2|<\pi$ and $a\le2$ to rule out $a(\theta_1-\theta_2)\in2\pi\mathbb Z\setminus\{0\}$. At $a=2$ the bound is strict ($<2\pi$) because the open strip has $|\theta|<\pi/2$, so injectivity still holds. For every $a>2$, Theorem 2 exhibits an actual conjugate collision and cancellation. There remains no gap between the positive range and the counterexample range.

---

## 4. Relation to archived work and scope

### 4.1 Relation to archived results

- Archived `smy3fiw8o/m2` (Part II) supplies the admissible-class definition (A1)–(A3), the complex fractional moment $F_{\mathcal Z}(w)$ on $\Re w>1$, absolute convergence (Theorem 2.1), the full-half-plane uniqueness (Theorem 4.5), and the radial-blindness theorem/quartet (Theorem 4.1).
- Archived `smy578f5e/m3` Theorem 2 proves cofinite integer-moment determinacy: equality of $F(m)$ for all integers $m\ge M$ ($M\ge2$) forces equality of the models. That is exactly the case $a=1$, $b=0$, $N_0=M$ of Theorem 1 above, where our hypothesis $\Re(b+aN_0)=M>1$ holds for all $M\ge2$. Theorem 1 additionally allows arbitrary complex shifts $b$, arbitrary real slopes $0<a\le2$, and every tail start $N_0$ with $\Re(b+aN_0)>1$, and gives the explicit meromorphic interpolant (1.3) with pole/residue reconstruction. The proof route (residue calculus on a meromorphic sum) is independent of the canonical-product proof of `smy578f5e/m3`.
- Archived `smy55x32g/m7` Theorem 1.1 proves finite complex-moment interpolation by finite off-line models; the present result concerns infinite affine-ray tails, which do determine. The two directions are complementary: finite lists never determine, whereas full rays with $0<a\le2$ always do, and rays with $a>2$ can fail dramatically (even against the empty model).
- No archived theorem is claimed as new. The new assertions are Theorem 1 outside the real-integer specialization, the meromorphic interpolation formula and residue reconstruction, and the sharp negative theorem for all slopes $a>2$.

### 4.2 Scope and limitations

1. **Abstract admissible models only.** Nothing here asserts that any constructed model is the zero multiset of $\xi$ or of an Euler product. RH is untouched. If $\mathcal Z_\xi$ is inserted as one of the models, Theorem 1 says the ray values determine it uniquely among admissible multisets; this is an information-theoretic statement, not a criterion for RH.
2. **Affine real rays only.** The exponent set is $\{b+an:n\ge N_0\}$ with real step $a>0$ and complex shift $b$. Other sparse sets (e.g. nonlinear sequences or complex steps) are not classified here. For $a>2$ the theorem states that universal uniqueness fails; it does not claim that every model pair or every shift $b$ fails.
3. **Convergence at the first sample.** The condition $\Re(b+aN_0)>1$ is exactly what makes every series in (1.2) absolutely convergent. At the boundary $\Re(b+aN_0)=1$ the individual complex moments need not converge absolutely; that boundary is not treated here for non-integer rays (the real integer case $M=2$ was handled separately in archived `smy578f5e/m3`).
4. **Symmetry not needed for uniqueness.** Uniqueness in Theorem 1 uses only (A2)–(A3), not the symmetry (A1); the counterexample models of Theorem 2 are nevertheless fully admissible.
5. **No quantitative stability claim.** The theorem is exact and set-theoretic; it does not give a numerical rate at which two models separate if their ray moments nearly agree. Such a rate would require additional lower bounds on differences of poles/residues not proved here.
6. **No literature-priority claim.** The tools used (complex powers with principal logarithm, local uniform convergence of meromorphic series, identity theorem, elementary trigonometry) are classical; the archived admissible-set framework is the project input; the affine-ray threshold theorem is derived here.

---

## 5. Deterministic verification

The script `verify.py` in this directory corroborates the exact formulas numerically at 60-digit precision and checks the threshold statements on explicit data. It verifies:

1. For several values of $a>2$ (including just above the threshold), the two-point model $\{\rho_a,\bar\rho_a\}$ satisfies $F(b+an)=0$ for $n=1,\dots,25$ to high precision, the collision $\rho_a^a=\bar\rho_a^{\,a}=-r^a$, and the residue cancellation $\rho_a^{-b}+\bar\rho_a^{-b}=0$.
2. For sample slopes $a\in(0,2]$ and complex shifts $b$ with $\Re(b+aN_0)>1$, the identity (1.3) between Taylor coefficients of $G_{\mathcal Z}$ and the moments $F(b+an)$, the residue formula (1.5), and the distinctness of poles for finite admissible models.
3. The integer specialization $a=1$, $b=0$, $N_0=2$ reproducing cofinite integer moments and residue reconstruction of each $\rho$.
4. Nonempty variants (1.9) for $a>2$.

The saved output is `verify_output.txt` and ends with `ALL CHECKS PASSED`. The numerics are corroborative; all statements are proved analytically in Sections 2–3.
