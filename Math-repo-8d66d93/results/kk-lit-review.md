# Literature status of the cone-restricted indefinite lattice sum

What is and is not in print, for the object

$$\zeta_Q^C(s)=\sum_{n\in C\cap\mathbb{Z}^2}Q(n)^{-s},\qquad Q(n)=a^2n_4^2-b^2n_0^2\ \text{(signature }(1,1)\text{)},$$

with $C$ a cone on which $Q$ has a fixed sign. Compiled after a four-lane search; every
citation marked **opened** was fetched and read, the rest are marked as such.

## 1. The object is named and standard

**G. S. Kopp, *Indefinite zeta functions*, Res. Math. Sci. 8 (2021)**, arXiv:1912.12364.
**Opened** (full text). Section 1:

> "However, if $Q$ is instead an indefinite quadratic form, the series in eq. (1.3) does
> not converge. One way to fix this issue it to restrict the sum to a closed subcone $C$ of
> the double-cone of positivity $\{v\in\mathbb{R}^g:Q(v)>0\}$. This gives rise to a partial
> indefinite zeta function
> $$\zeta_Q^C(s):=\sum_{(n_1,\dots,n_g)\in C\cap\mathbb{Z}^g}\frac{1}{Q(n_1,\dots,n_g)^s}.\qquad(1.4)$$
> However, unlike the Epstein zeta function, this partial zeta function does not satisfy a
> functional equation."

So (1.4) *is* our object, the cone restriction *is* the standard device, and the author's
own completed objects are stated for $\operatorname{Re}s>1$. Two limits of the citation:
Kopp does not prove a convergence theorem for (1.4) in this passage, and his worked $g=2$
specialisation is to norm forms of real quadratic fields — integer coefficients — not to
irrational-ratio forms $n_4^2-r^2n_0^2$.

## 2. The convergence threshold, and why our earlier statements were wrong

On a proper cone $Q\asymp|n|^2$, so $\zeta_Q^C$ converges **iff $s>1$**, not for all $s>0$.
At rational ratio the full chamber also converges **iff $s>1$**. At irrational ratio the full
chamber diverges for every $s>0$ because the summand does not tend to $0$. Verified
numerically (see `kk-simul.py` and the swarm record) and consistent with Kopp's
$\operatorname{Re}s>1$. The physical case is $s=D/2=3$, above the threshold, so no physics
changes.

## 3. The depth is a classical invariant

The quantity $D(r)=\inf_{(p,q)\neq0}|p^2-r^2q^2|$ is, up to normalisation, the
**homogeneous minimum** $M(f)=\inf|f(p,q)|/\sqrt{|\det f|}$ of the binary form.

**B. Springborn, *The hyperbolic geometry of Markov's theorem on Diophantine approximation
and quadratic forms*, Enseign. Math. 63 (2017) 333–373**, arXiv:1702.05061.
**Opened.** Equation (15) defines $M(f)$; and "$M(f)=2/L(x)$", relate it to the Lagrange
number $L(x)$ of the root, with $L(x)=\infty$ the spectral form of bad approximability.

**M. Choudhuri, S. G. Dani, *On values of binary quadratic forms at integer points*,
Math. Res. Lett. 22 (2015) 1023–1045**, arXiv:1404.5163. **Opened** (Remark 3.1): a bounded
geodesic gives a gap at $0$, i.e. badly approximable $\Rightarrow D(r)>0$.

**S. G. Dani, A. Nogueira, *Continued fractions for complex numbers and values of binary
quadratic forms*, Trans. Amer. Math. Soc. 366 (2014) 3553–3583**, arXiv:1102.3754.
**Opened** (full text). The real case appears only as an example: *"if $\lambda$ is a badly
approximable number … then for the values of the quadratic form $Q(z_1,z_2)=(z_1-\lambda
z_2)z_2$, it may be seen that $0$ is an isolated point of the set of values"*. The paper
contains **zero** occurrences of "zeta" and no Dirichlet series.

## 4. The two books, and why they cannot contain the claim

**J. W. S. Cassels, *An Introduction to Diophantine Approximation*, Cambridge Tracts in
Mathematics and Mathematical Physics 45, CUP 1957.** Not opened (in copyright, not
available in full text). Contents, from publisher metadata: 1. Homogeneous Approximation;
2. The Markoff Chain; 3. Inhomogeneous Approximation; 4. Uniform Distribution;
5. Transference Theorems; 6. Rational Approximation to Algebraic Numbers. Roth's Theorem;
7. Metrical Theory; 8. The Pisot–Vijayaraghavan Numbers. **No chapter on zeta functions or
Dirichlet series.** Google Books' keyword extraction for the volume contains "continued
fraction", "homogeneous", "Markoff", "linear forms", "Kronecker" and no zeta or series
terminology.

**W. M. Schmidt, *Diophantine Approximation*, Lecture Notes in Math. 785, Springer 1980.**
Not opened. Contents: Approximation to Irrational Numbers by Rationals; Simultaneous
Approximation; Games and Measures; Integer Points in Parallelepipeds; Roth's Theorem;
Simultaneous Approximation; Approximation by Algebraic Numbers. Again **no chapter on zeta
functions**.

Neither book is a zeta-function book. A convergence criterion for a Dirichlet series would
require a chapter, and neither has one.

## 5. What the literature does and does not contain

| statement | status |
|---|---|
| the object $\zeta_Q^C$, cone restriction | **Kopp (2021)** — cite |
| proper cone converges iff $s>1$ | folklore, one-line comparison; not stated as a theorem anywhere opened |
| full chamber, irrational ratio: diverges for all $s>0$ | **not found** anywhere |
| full chamber, rational ratio: converges iff $s>1$ | **not found** anywhere |
| general convergence of indefinite theta series (theta, not Dirichlet) | Westerholt-Raum arXiv:1608.08874 Thm I; Zhang, Acta Arith. 215 (2024); Zwegers (2002); Vigneras (1977) |
| non-rational isotropic parts | Westerholt-Raum: *"related to Roth's theorem. These cases are not studied"* |
| depth $=M(f)$, bad approximability $\leftrightarrow$ Lagrange spectrum | Springborn (2017); Choudhuri–Dani (2015) |
| a lattice sum whose convergence $\Leftrightarrow$ bad approximability | **not found** |
| anything in the compact-timelike-direction physics literature | **negative, structurally**: Matsuda–Seki (PRD 63 (2001) 065014, NPB 599 (2001) 119) are gravitons only (verified: zero occurrences of "scalar") and replace the discrete KK sum by an integral, so the question cannot arise |

## 6. Recommended wording, no stronger than the evidence

> The cone-restricted indefinite zeta function is standard [Kopp 2021]. The unrestricted
> chamber sum is a different object: it diverges for every $s$ when the ratio $b/a$ is
> irrational, and converges iff $s>1$ when the ratio is rational. We have not found this
> dichotomy stated in the literature. It is the Dirichlet-series analogue of the classical
> fact that a binary quadratic form with badly approximable roots has a positive homogeneous
> minimum [Springborn 2017], and of the failure of the Oppenheim conjecture in two variables
> [Choudhuri–Dani 2015].

**What is still unverified, and should not be claimed:** that no one has stated the
dichotomy. Two books were read only via their contents tables, not their bodies; a search
of neither is exhaustive. The honest form of the claim is "we have not found it", not "it is
not in the literature".

### 6.1 Attempts to check the two book indexes, all refused

An attempt was made to verify the contents of the two books' indexes directly. Every
automated route refused access, and none was worked around:

| route | result |
|---|---|
| Google Books search-inside (Cassels, id `lbwrAAAAYAAJ`) | CAPTCHA |
| Google Books API for the same volume | no volume data returned |
| HathiTrust catalogue and full-text search | Cloudflare "Just a moment" challenge |
| Springer Link, Schmidt (DOI 10.1007/978-3-540-38645-2) | bot challenge |
| archive.org search-inside, lending copies `introductiontodi0000cass`, `diophantineappro0000schm` | "Item not available" (session required) |
| AMS Bulletin review of Cassels (S0002-9904-1958-10167-6) | "Verifying your connection" challenge |
| zbMATH reviews, Zbl 0077.04801 and Zbl 0421.10019 | contents unavailable due to conflicting licences |

**The index check is also the wrong test.** Even if the word "zeta" appears in Cassels'
index — plausible, since Riemann's zeta function arises in Diophantine approximation (Roth's
theorem, the Pisot problem, distribution of primes) — that would not show that the book
contains a convergence criterion for a cone-restricted indefinite Dirichlet series. What
bears on the claim is whether either book *treats* such an object, and the chapter lists
answer that: no chapter of either book is about zeta functions.

To move from "we have not found it" to "checked and absent" requires opening the books:
archive.org lending copies are `introductiontodi0000cass` and `diophantineappro0000schm`
(free account, search inside, back-matter index), or a library copy.
