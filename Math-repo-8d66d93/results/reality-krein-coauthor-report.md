# Short report: Krein-space dilation, QSVD/QSVT and quantum algorithms vs. *Reality and enantiomorphy of modular tensor categories*

**To:** [coauthor]  
**Re:** `results/tex/reality.tex`, `results/tex/krein-qc.tex`, `results/tex/krein-channels.tex`  
**Status:** investigation complete; corrections applied in commit `d2c1ee4`.

## Summary

We investigated whether the Krein-space dilation/Witt-extension technique of `krein-qc.tex`,
quantum singular value decomposition (QSVD/QSVT), or quantum algorithms connect to the
modular-tensor-category reality results of `reality.tex`. **No theorem-level bridge exists in
the literature, and before the incorporation below the two papers' citation graphs were
disjoint and their objects had different types** (linear Hermitian involutions vs C-linear
anti-braided autoequivalences vs antiunitary conjugations; finite quadratic forms vs complex
Hermitian spaces; exact cyclotomic data vs approximate block-encoded polynomial calculus). The
genuine connections that survive are now incorporated as **Section 11 (`sec:connections`) of
`reality.tex`**. The full synthesis is in `results/reality-quantum-connections.md`; member
reports are in `.ultramath/smxpjlvt1/m{1..6}/`.

## The three corrections (commit `d2c1ee4`)

1. **`reality.tex`, Definition `def:reality` (Kramers signs).**
   The unrestricted assertion $\eta_a=\alpha_a\in\{\pm1\}$ on every $\sigma$-fixed anyon does
   not follow from the stated $\mathbb C$-linear $\sigma$ and monoidal
   $\alpha:\sigma^2\Rightarrow\mathrm{id}$. Counterexample:
   $\mathcal C=\mathrm{Vec}_{\mathbb Z_3}\boxtimes\mathrm{Vec}_{\mathbb Z_3}^{\mathrm{rev}}$
   with $q(x,y)=x^2/3-y^2/3$, factor swap $\tau(x,y)=(y,x)$, and
   $\alpha_{(x,y)}=\psi(x)\psi(y)$ ($\psi(1)=\zeta_3$): the coherence holds and $(1,1)$ is
   $\tau$-fixed, but $\eta_{(1,1)}=\zeta_3^2\notin\{\pm1\}$ (it is not self-dual).
   *Fix applied:* $\eta_a=\alpha_a\in\{\pm1\}$ is now stated only on **self-dual** fixed
   anyons; in general $\eta_a=\alpha_a\in\mathbb C^\times$ is a character on the
   $\sigma$-fixed fusion subcategory. Pointed theorems (`thm:kramers`) are unaffected.

2. **`krein-qc.tex`, Definition `def:krein` (Krein signature).**
   The definition previously allowed $\eta=-I$ ($p=0$), contradicting the non-compactness
   statement for $U(p,q)$. *Fix applied:* a Krein space now has at least one positive and at
   least one negative eigenvalue, and $U(p,q)$ is non-compact since $p,q\ge1$.

3. **`reality.tex`, §metaplectic (the $N=3$ case).**
   An internal draft had the wrong $N=3$ fusion rule $Y_1^2=1+Z$ ($M_4=2$, signature $(3,1)$).
   *Fix applied:* the paper now records the correct case
   $\mathrm{SO}(3)_2\simeq\mathrm{SU}(2)_4$: simples $1,Z,X_1,X_2,Y_1$ with dimensions
   $1,1,\sqrt3,\sqrt3,2$ and $Y_1^{\otimes2}=1\oplus Z\oplus Y_1$ (hence $M_4=3$ and signature
   $(6,3)$ in the centre factor-swap construction). The incorrect $(3,1)$ appeared only in the
   internal report, not in the paper.

## What survives (brief)

- **Shared form-theoretic skeleton:** orthogonal decomposition and isometry extension/Witt
  cancellation hold for Hermitian forms over $\mathbb C$ and for finite metric groups; anti-isometry
  extension fails for metric groups ($\mathbb Z_{25}$ Lagrangian, order-$128$ $B\oplus C$ example).
- **Anti-involution forces split-hyperbolic decomposition** (Hermitian balanced signature;
  odd-order `thm:oddinv`; 2-primary symplectic correction `thm:square`).
- **New elementary signatures from $\mathbb Z_2^T$ data:** the pointed anomaly equals the sign of
  the signature of $D_\eta=\operatorname{diag}(\theta(a)\eta(a))$ ($p+q=|A^\sigma|$,
  $p-q=\sqrt{|A|}\,Z(\mathbb{RP}^4)$); fixed-tuple fusion spaces carry a unitary involution with
  signature $p-q=\operatorname{Tr}(\sigma|_V)$; the centre factor swap gives
  $\bigl(M(M+1)/2,M(M-1)/2\bigr)$.
- **Braid reversal vs conjugation:** a linear anti-braided $F$ acts by generator inversion
  $\iota_n$; antiunitary $T=K$ exists for chiral Ising/Fibonacci/pointed braid representations
  too, so antiunitary braid symmetry does not detect categorical reality.
- **No QSVD/QSVT advantage:** unitary braid/modular matrices have all singular values $1$; a gap
  lemma gives $|\operatorname{Im}\tau_n|\ge1$ for non-real pointed Gauss sums. For the family
  $(Z_2)^n$ with $q=\frac14\sum x_i$ and $n\equiv2\pmod4$, $\tau_1=\pm2^{n/2}i$ has normalised
  imaginary part $2^{-n/2}$, so amplitude estimation needs $\Omega(2^{n/2})$ queries while exact
  evaluation is polylog. The only genuine quantum links are braid gates/QSVT compilation and BQP-complete
  link-invariant approximation, neither deciding reality.

## The six bridge questions that remain open

These six questions are now recorded in the Open Problems section of `reality.tex` (items 7–12).

1. **Signature mod 8 / lattice realisation.** Is there a natural Hermitian/Krein lattice whose
   signature mod 8 is the Gauss-sum phase $c(A,q)$ and which respects anti-isometries and
   condensation? (Only the external Milgram/Kawauchi–Kojima statement is known; it is
   non-injective.)
2. **Anti-isometry extension criterion.** Characterise when an anti-isometry of a non-degenerate
   real subgroup $B\le A$ extends to a real $A$ (equivalently when $B^\perp$ is real up to the
   residue of $B$); the minimal order of such a failure ($128$ is one example) is also open.
3. **Non-pointed anomaly as a natural signature.** Is there a weighted ($d_a^2$) or centre-based
   construction generalising the pointed $D_\eta$ signature and retaining more than the sign of
   $Z(\mathbb{RP}^4)$?
4. **$2$-primary anti-involution criterion.** The exact criterion for $2$-groups (`thm:square` is
   necessary not sufficient; `rem:d8` shows the abelianised obstruction is insufficient) is open
   in `reality.tex`; complexity is NP, with only a Grover $\sqrt{|G|}$ analogy.
5. **Centre factor-swap signature.** Does $\bigl(M(M+1)/2,M(M-1)/2\bigr)$ detect chirality,
   multiplicities or Frobenius–Schur indicators beyond $M$, and how does it depend on
   $(\sigma,\alpha)$?
6. **QSVD Schmidt spectra.** Can QSVD/variational QSVD extract a categorical invariant (rank drop,
   gap, chirality) from braid-generated states $\rho(\beta)|0\rangle$ in large fusion spaces faster
   than exact classical algebra? No theorem links a Schmidt-spectral property to reality/chirality.

No other bridge questions survived the falsification pass; all six above remain genuinely open.
