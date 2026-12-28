# Higher-rank adelic Kaluza--Klein: the GL₂ automorphic spectrum, Eisenstein scattering, and obstructions to circle local factors

**Member m1, swarm `smxvgo1ze`, direction d8 (higher-rank automorphic adelic KK).**

All files of this direction are in `.ultramath/smxvgo1ze/m1/`:
[`checks.py`](checks.py) (reproducible script) and [`checks.txt`](checks.txt) (saved output).
The report is self-contained; standard automorphic inputs are stated explicitly in §3.1 and listed in the ledger (§6).

---

## 0. Summary

The dossier studies four languages for Kaluza--Klein (KK) momentum towers: the archimedean circle, the compact p-adic circles, the multiplicative adelic quotient \(C_{\mathbb Q}^1\), and the additive quotient \(\mathbb A_{\mathbb Q}/\mathbb Q\).
The question is what a single rigorous global adelic framework can mean that contains the archimedean circle (possibly prime-restricted) and the p-adic/adelic local models.

This report tests the **higher-rank** option: replace the abelian idele class group \(C_{\mathbb Q}^1\) by the non-abelian quotient
\[
X^1 \;=\; \mathrm{GL}_2(\mathbb Q)\backslash \mathrm{GL}_2(\mathbb A_{\mathbb Q})^1,
\qquad
\mathrm{GL}_2(\mathbb A_{\mathbb Q})^1=\{g:|\det g|_{\mathbb A}=1\},
\]
with the Laplace/Casimir operator \(\Delta\). Its \(K_f\)-invariant part, \(K_f=\prod_p \mathrm{GL}_2(\mathbb Z_p)\), is the modular surface \(SL_2(\mathbb Z)\backslash\mathbb H\); the spectral decomposition (standard, §3.1) has a discrete cuspidal part and an Eisenstein continuous part.

**Main results.**

1. **Local obstruction (Theorem A, §2.3).** For every prime \(p\) and every \(\alpha>0\), neither the p-adic compact-circle spectral zeta
   \[
   \zeta_{\alpha,p}(s)=\frac{p-1}{p^{\alpha s}-p}
   \]
   nor its vacuum-added version
   \[
   E_p(w)=1+\zeta_{\alpha,p}(s)\big|_{w=\alpha s}
        =\frac{1-p^{-w}}{1-p^{1-w}}
        =\frac{\zeta_p(w-1)}{\zeta_p(w)},\qquad \zeta_p(w)=(1-p^{-w})^{-1},
   \]
   can occur as a local factor, or as a finite product/quotient of local factors, of unitary irreducible representations of \(\mathrm{GL}_2(\mathbb Q_p)\) at the same spectral parameter.
   In the variable \(v=p^{-s}\), \(E_p\) has a zero at \(v=1\) and a pole at \(v=1/p\), whereas every unitary local \(L\)-factor of \(\mathrm{GL}_2(\mathbb Q_p)\) is zero-free and has all poles in \(|v|\ge p^{-1/2}\) (Satake bound \(|\beta_j|\le p^{1/2}\)). The unrenormalized \(\zeta_{\alpha,p}(s)\) vanishes as \(\Re s\to+\infty\) while every finite product/quotient of local factors tends to \(1\). The coefficient growth \( \varphi(p^n)=(p-1)p^{n-1}\) versus \(O((n+1)p^{n/2})\) gives a second, elementary proof.
2. **Multiplicity obstruction (Theorem B, §2.4).** The level-\(n\) shell of the p-adic circle has multiplicity \(\varphi(p^n)=(p-1)p^{n-1}\). For any irreducible generic representation \(\pi_p\) of \(\mathrm{GL}_2(\mathbb Q_p)\) of conductor \(p^m\), Casselman's newvector theorem gives
   \[
   \dim \pi_p^{K_0(p^n)}=\max(0,n-m+1)\le n+1.
   \]
   Since \(\varphi(p^n)/(n+1)\to\infty\) exponentially, the p-adic circle shell cannot be identified with the \(K_0(p^n)\)-invariants of any such representation.
3. **Global higher-rank spectral zeta (§3).** For the modular surface the Plancherel theorem gives the continuous spectral measure \(\frac{dr}{4\pi}\) on \(r\in\mathbb R\) (\(\lambda=\frac14+r^2\)). Hence the Eisenstein spectral zeta is exactly
   \[
   Z_E(s)=\frac{1}{4\pi}\int_{\mathbb R}\Bigl(\frac14+r^2\Bigr)^{-s}dr
   =\frac{2^{2s-3}}{\sqrt\pi}\frac{\Gamma(s-\frac12)}{\Gamma(s)},\qquad \Re s>\frac12,
   \]
   with simple poles at \(s=\frac12,\frac12-1,\frac12-2,\ldots\) and residue
   \[
   \operatorname{Res}_{s=1/2}Z_E(s)=\frac{1}{4\pi}.
   \]
   The continuous heat trace is exactly
   \[
   \Theta_E(t)=\frac{1}{4\pi}\int_{\mathbb R}e^{-t(1/4+r^2)}dr
   =\frac{e^{-t/4}}{4\sqrt{\pi t}}.
   \]
   By Selberg's Weyl law (standard input) the cuspidal spectral zeta
   \(Z_{\rm cusp}(s)=\sum_{j\ge1}\lambda_j^{-s}\) converges for \(\Re s>1\) and has a simple pole at \(s=1\) with residue
   \[
   \operatorname{Res}_{s=1}Z_{\rm cusp}(s)=\frac{|\mathbb F|}{4\pi}=\frac1{12}
   \qquad (|\mathbb F|=\pi/3).
   \]
   Thus the higher-rank spectrum has two independent polar invariants, at \(s=\frac12\) (continuous/Eisenstein) and at \(s=1\) (cuspidal), and is not a single Euler product over local circle factors.
4. **Scattering--abelianization identity (Theorem F, §3.4).** With \(\Lambda(s)=\pi^{-s/2}\Gamma(s/2)\zeta(s)\), \(\varphi(s)=\Lambda(2s-1)/\Lambda(2s)\) the scattering matrix of the Eisenstein series, \(Z_\infty(s)=2R^{2s}\zeta(2s)\) the archimedean circle zeta and \(Z_R^{ab}(s)=R^{2s}(\zeta(2s-1)/\zeta(2s)^2-1)\) the abelian \(C_{\mathbb Q}^1\) zeta (dossier input, swarm `smxvenfuf` m3), one has the exact identity
   \[
   Z_\infty(s)\Bigl(1+\frac{Z_R^{ab}(s)}{R^{2s}}\Bigr)
   =
   2R^{2s}\,\frac{\Gamma(s)}{\sqrt\pi\,\Gamma\!\left(\frac{2s-1}{2}\right)}\,\varphi(s).
   \]
   Thus the abelian adelic KK zeta and the archimedean circle zeta are exactly the scattering determinant of the higher-rank Eisenstein sector, up to elementary gamma factors. The non-abelian cuspidal sector is additional and independent of this identity.
5. **Conclusion (§4).** A single rigorous global adelic framework can contain the archimedean circle and the abelian \(C_{\mathbb Q}^1\) tower through the GL₂ Eisenstein/scattering sector (Theorem F), and the p-adic circle local zetas are ratios of shifted GL₁ local factors at *different* arguments (Lemma 2.1). It cannot contain the p-adic compact-circle KK local factors as local components of any unitary GL₂ automorphic representation (Theorems A and B), nor can the full higher-rank spectral zeta be an Euler product of local circle zetas (§3.3).

**Novelty.** The new results are the local and multiplicity obstructions of Theorems A and B, the scattering--abelianization identity of Theorem F, and the exact polar comparison of Theorem E (with the explicit Eisenstein zeta and heat trace of Theorem C); standard automorphic inputs are isolated in §3.1 and the ledger.

---

## 1. The four tower languages and the higher-rank replacement

We recall the dossier data used below (read-only inputs).

### 1.1 Archimedean circle
For a circle \(S^1(L)=\mathbb R/L\mathbb Z\) with \(R=L/(2\pi)\), the Laplacian eigenvalues are \(k^2/R^2\), \(k\in\mathbb Z\), and the spectral zeta is
\[
Z_\infty(s)=\sum_{k\in\mathbb Z\setminus\{0\}}\Bigl(\frac{k^2}{R^2}\Bigr)^{-s}=2R^{2s}\zeta(2s).
\]
It has a simple pole at \(s=\frac12\) with residue \(R\) (since \(2R^{2s}\zeta(2s)\sim 2R\cdot \frac{1}{2(s-1/2)}=R/(s-1/2)\)) and trivial zeros at \(s=-n\), \(n\ge1\). The heat trace is \(\Theta_\infty(t)=\sum_{k\in\mathbb Z}e^{-tk^2/R^2}\sim R\sqrt{\pi/t}\).

### 1.2 p-adic compact circle
Let \(p\) be prime and \(S^1_p(L)=L\mathbb Z_p\subset\mathbb Q_p\), normalized by \(|p|_p=p^{-1}\). The compact-group Vladimirov operator \(D_\alpha\) (\(\alpha>0\)) has spectrum
\[
0\ \text{(multiplicity }1),\qquad p^{\alpha n}\ \text{(multiplicity }\varphi(p^n)=(p-1)p^{n-1}\text{)},\quad n\ge1,
\]
and spectral zeta (dossier, swarm `smxvenfuf` m2)
\[
\zeta_{\alpha,L,p}(s)=\frac{(p-1)|L|_p^{\alpha s}}{p^{\alpha s}-p},\qquad
\zeta_{\alpha,p}(s):=\zeta_{\alpha,1,p}(s)=\frac{p-1}{p^{\alpha s}-p}.
\]
It has simple poles at \(s=\frac1\alpha+\frac{2\pi i k}{\alpha\log p}\), \(k\in\mathbb Z\), all with residue \(\frac{p-1}{p\alpha\log p}\). For \(L=1\) the multiplicities of the shells \(\{|\xi|_p=p^n\}\subset\mathbb Q_p/\mathbb Z_p\) are \(\varphi(p^n)\).

### 1.3 Multiplicative adelic quotient \(C_{\mathbb Q}^1\)
Let \(C_{\mathbb Q}^1=\mathbb A_{\mathbb Q}^1/\mathbb Q^\times\). Its dual group is the group of primitive Dirichlet characters \(\chi\) (including the trivial character of conductor \(1\)); the momentum of \(\chi\) is its conductor \(N_\chi\), and the KK operator with scale \(R\) has eigenvalues \(N_\chi^2/R^2\) (dossier, swarm `smxvenfuf` m3). With \(P(f)=\#\{\chi\text{ primitive}:N_\chi=f\}=\sum_{d\mid f}\mu(f/d)\varphi(d)\),
\[
Z_R^{ab}(s)=R^{2s}\Bigl(\frac{\zeta(2s-1)}{\zeta(2s)^2}-1\Bigr).
\]
It has a simple pole at \(s=1\) of residue \(R^2/(2\zeta(2)^2)\), is regular at \(s=\frac12\) with value \(-R\), has poles at \(s=\rho/2\) for nontrivial zeros \(\rho\) of \(\zeta\), and double poles at \(s=-n\), \(n\ge1\), from the trivial zeros \(2s=-2n\) of \(\zeta(2s)\).

### 1.4 Additive quotient
For \(\mathbb A_{\mathbb Q}/\mathbb Q\) the product formula forces any product-formula kinetic symbol to be scalar; the renormalized additive model of swarm `smxveokvc` m5/m8 has compact resolvent for suitable weights but divisor-counting growth beating every power, so its spectral zeta diverges for all \(s>0\). We do not use or duplicate that model; we only cite it as the additive contrast.

### 1.5 Higher-rank replacement
Let \(G=\mathrm{GL}_2\) over \(\mathbb Q\), \(Z\) its center, and
\[
X^1=G(\mathbb Q)\backslash G(\mathbb A_{\mathbb Q})^1,\qquad
G(\mathbb A_{\mathbb Q})^1=\{g\in G(\mathbb A_{\mathbb Q}):|\det g|_{\mathbb A}=1\}.
\]
We equip \(X^1\) with Tamagawa measure and the Casimir/Laplace operator \(\Delta\). The \(K_f\)-invariant subspace \(L^2(X^1)^{K_f}\), \(K_f=\prod_p\mathrm{GL}_2(\mathbb Z_p)\), identifies (up to a finite multiplicity and compact abelian factor; strong approximation) with \(L^2(SL_2(\mathbb Z)\backslash\mathbb H)\), \(\mathbb H=\{z=x+iy:y>0\}\), with
\[
\Delta=-y^2(\partial_x^2+\partial_y^2),\qquad d\mu=\frac{dx\,dy}{y^2}.
\]
All numerical constants below are computed for \(SL_2(\mathbb Z)\backslash\mathbb H\); the adelic normalization changes only the volume factor and is stated explicitly where used.

---

## 2. Local obstructions: p-adic circle factors are not GL₂ local factors

### 2.1 The p-adic circle local factor in the \(v\)-plane

**Lemma 2.1.** Let \(w=\alpha s\) and \(v=p^{-w}=p^{-\alpha s}\). Then
\[
E_p(w):=1+\zeta_{\alpha,p}(s)
=1+\frac{p-1}{p^{\alpha s}-p}
=\frac{1-p^{-w}}{1-p^{1-w}}
=\frac{\zeta_p(w-1)}{\zeta_p(w)},
\qquad \zeta_p(w)=\frac1{1-p^{-w}}.
\]
As a function of \(v\),
\[
E_p=\frac{1-v}{1-pv}=\sum_{n\ge0}\varphi(p^n)p^{-nw}
=1+\sum_{n\ge1}(p-1)p^{n-1}p^{-nw}.
\]
It has a simple zero at \(v=1\) (\(w\in\frac{2\pi i}{\log p}\mathbb Z\)) and a simple pole at \(v=1/p\) (\(w\in 1+\frac{2\pi i}{\log p}\mathbb Z\)).

*Proof.* The algebra is immediate:
\[
1+\frac{p-1}{p^w-p}=\frac{p^w-p+p-1}{p^w-p}=\frac{p^w-1}{p^w-p}
=\frac{1-p^{-w}}{1-p^{1-w}}.
\]
The geometric series \(\frac{1-v}{1-pv}=(1-v)\sum_{n\ge0}p^nv^n=1+\sum_{n\ge1}(p^n-p^{n-1})v^n\) gives the coefficients \(\varphi(p^n)=(p-1)p^{n-1}\). The zero and pole are read off from numerator and denominator. Also \(\zeta_p(w-1)/\zeta_p(w)=\frac{1-p^{-w}}{1-p^{1-w}}\). ∎

Note that \(E_p\) is a ratio of two **shifted** degree-one local factors, \(E_p(w)=\zeta_p(w-1)/\zeta_p(w)\): numerator and denominator are evaluated at \(w-1\) and \(w\), not at the same parameter. This shift is the source of the obstruction below.

### 2.2 Unitary GL₂ local \(L\)-factors and their Satake window

We use the standard classification of the unitary dual of \(\mathrm{GL}_2(\mathbb Q_p)\) (Casselman, Bump; see the ledger). We record the consequence needed here.

**Lemma 2.2 (Satake window).** Let \(\pi_p\) be an irreducible unitary representation of \(\mathrm{GL}_2(\mathbb Q_p)\) and let \(L_p(s,\pi_p)\) be its local \(L\)-factor in the standard normalization where \(L_p(s,\chi\circ\det)=(1-\chi(p)p^{-s})^{-1}\) for a unitary character \(\chi\). Then
\[
L_p(s,\pi_p)=\prod_{j=1}^{d}(1-\beta_j p^{-s})^{-1},\qquad d\in\{0,1,2\},
\]
where every \(\beta_j\) satisfies \(|\beta_j|\le p^{1/2}\). In particular:
* \(L_p(s,\pi_p)\) is zero-free on \(\mathbb C\);
* in the variable \(v=p^{-s}\), all its zeros and poles lie in \(|v|\ge p^{-1/2}\);
* its Dirichlet coefficients \(a_n\) (defined by \(L_p(s,\pi_p)=\sum_{n\ge0}a_np^{-ns}\)) satisfy \(|a_n|\le(n+1)p^{n/2}\).

*Proof (sketch of the standard classification).* If \(\pi_p\) is a one-dimensional character \(\chi\circ\det\) with \(\chi\) unramified, then \(d=1\) and \(|\beta_1|=|\chi(p)|=1\le p^{1/2}\) (if \(\chi\) is ramified, \(d=0\)). If \(\pi_p\) is an unramified principal series \(\mathrm{Ind}(\chi_1,\chi_2)\) with \(\chi_i=\chi|\cdot|^{s_i}\), unitarity forces \(\chi_1/\chi_2=\chi|\cdot|^{2\sigma}\) with \(|\sigma|<\frac12\) after multiplying by a unitary character, so \(\beta_1=\chi_1(p),\beta_2=\chi_2(p)\) satisfy \(|\beta_1|,|\beta_2|\le p^{1/2}\); in the tempered boundary \(\sigma=0\) both have modulus \(1\). For a Steinberg twist \(St\otimes\chi\), \(d=1\) and \(|\beta_1|\in\{1,p^{\pm1/2}\}\) (depending on the \(L\)-factor normalization); for a supercuspidal representation \(d=0\) (the local \(L\)-factor is \(1\)); for ramified principal series the \(L\)-factor is a product of at most two degree-one factors with \(|\beta_j|\le p^{1/2}\). In all cases \(d\le2\) and \(|\beta_j|\le p^{1/2}\). The coefficient bound follows from \(a_n=h_n(\beta_1,\dots,\beta_d)\), the complete homogeneous symmetric polynomial of degree \(n\), which is a sum of at most \((n+1)\) monomials of modulus at most \(p^{n/2}\) for \(d\le2\). ∎

(If a different normalization of \(L\)-factors is used, the bound becomes \(|\beta_j|\le p^{1/2}\) in unitary normalization; the statements below are normalization-invariant because they only use that the Satake parameters lie in a fixed annulus and that local \(L\)-factors are zero-free.)

### 2.3 Theorem A (local-factor obstruction)

**Theorem A.** Fix a prime \(p\), \(\alpha>0\), \(c>0\) and \(d\in\mathbb C\).
1. For every finite collection of irreducible unitary representations \(\pi_1,\dots,\pi_r\) of \(\mathrm{GL}_2(\mathbb Q_p)\) and nonzero integers \(\varepsilon_i\in\mathbb Z\), evaluated at the **same** argument \(cs+d\),
   \[
   E_p(cs+d)\ne \prod_{i=1}^r L_p(cs+d,\pi_i)^{\varepsilon_i},
   \qquad
   \zeta_{\alpha,p}(cs+d)\ne \prod_{i=1}^r L_p(cs+d,\pi_i)^{\varepsilon_i}.
   \]
   In particular, at the natural parameter \(d=0,c=1\), neither \(E_p\) nor \(\zeta_{\alpha,p}\) is a finite product/quotient of unitary \(\mathrm{GL}_2(\mathbb Q_p)\) local \(L\)-factors.
2. For a single irreducible unitary \(\pi_p\) and any \(c>0,d\in\mathbb C\),
   \[
   E_p(cs+d)\ne L_p(s,\pi_p)
   \quad\text{and}\quad
   \zeta_{\alpha,p}(cs+d)\ne L_p(s,\pi_p).
   \]
3. In particular, the p-adic compact-circle KK local zeta cannot be an unramified automorphic local \(L\)-factor of \(\mathrm{GL}_2(\mathbb Q_p)\) (at any fixed normalization), nor can the vacuum-added partition function \(E_p\) be one; and at the common natural parameter neither is a finite product/quotient of such local factors.

*Proof.*
(1) Put \(w=cs+d\) and \(v'=p^{-w}=p^{-d}(p^{-s})^c\). By Lemma 2.1, \(E_p(w)\) has a pole at \(v'=1/p\), where \(|v'|=1/p<p^{-1/2}\). By Lemma 2.2, every factor \(L_p(cs+d,\pi_i)\) has all its zeros and poles in \(|v'|\ge p^{-1/2}\), and is zero-free; the same is true for any finite product/quotient (zeros/poles of a quotient occur only at poles/zeros of its factors). Hence the right side has no pole in \(|v'|<p^{-1/2}\), while \(E_p(cs+d)\) has one at \(v'=1/p\). This proves the first inequality for \(E_p\).

For \(\zeta_{\alpha,p}(cs+d)\), write \(v=p^{-s}\) and let \(\Re s\to+\infty\) (so \(v\to0\) and \(p^{-\alpha(cs+d)}\to0\) in modulus). Then
\[
\zeta_{\alpha,p}(cs+d)=\frac{p-1}{p^{\alpha(cs+d)}-p}
\longrightarrow 0 .
\]
On the other hand, every factor \(L_p(cs+d,\pi_i)\) tends to \(1\) as \(\Re s\to+\infty\) (equivalently \(v'\to0\)), because its numerator is a polynomial with constant term \(1\); hence any finite product/quotient tends to \(1\), not \(0\). This proves the second inequality.

(2) For a single \(L_p(s,\pi_p)\), \(E_p(cs+d)\) has a zero: in the variable \(v=p^{-s}\), solve \(p^{-d}v^c=1\) (a nonempty set of solutions); a single local \(L\)-factor is zero-free. For \(\zeta_{\alpha,p}(cs+d)\), the limit as \(\Re s\to+\infty\) is \(0\), while \(L_p(s,\pi_p)\to1\). ∎

**Remark 2.2.1 (why per-factor shifts are excluded).** If one allows a *different* affine reparametrization for each factor, the pole can be moved into the Satake window: for example
\[
E_p\bigl(s+\tfrac12\bigr)=\frac{1-p^{-1/2}v}{1-p^{1/2}v}
\]
is a quotient of two degree-one unitary factors with \(\beta=p^{\pm1/2}\). Such per-factor shifts destroy the meaning of a single global \(L\)-function normalization (a global automorphic \(L\)-function evaluates every local factor at the same global parameter \(s\)); Theorem A(1) is therefore the correct normalization-invariant statement.

**Remark 2.3 (coefficient growth).** An even more elementary proof of (1) for \(E_p\) is coefficient growth. Expanding \(E_p(w)=\sum_{n\ge0}\varphi(p^n)p^{-nw}\) gives coefficients growing like \(p^n\); by Lemma 2.2 a unitary GL₂ local factor has coefficients bounded by \((n+1)p^{n/2}\). Thus already the first few Taylor coefficients cannot match for large \(n\). The table in `checks.txt` §E records the comparison for \(p=2,3,5,7\).

**Remark 2.4 (what \(E_p\) really is).** By Lemma 2.1, \(E_p(w)=\zeta_p(w-1)/\zeta_p(w)\) is a ratio of GL₁ local factors at two different arguments. Thus the p-adic compact-circle KK tower is naturally a *quotient of shifted abelian local factors*, not a local factor of a single higher-rank automorphic representation. The Tate local functional equation attaches such ratios to shifts \(w\) and \(w-1\); this is the precise sense in which the p-adic circle zeta is "abelian of shift type".

### 2.4 Theorem B (multiplicity/newvector obstruction)

Let \(K_0(p^n)\subset \mathrm{GL}_2(\mathbb Z_p)\) be the standard compact open subgroup of matrices whose lower-left entry is \(0\pmod{p^n}\). We use Casselman's newvector theorem (standard, see ledger):

> For an irreducible generic representation \(\pi_p\) of \(\mathrm{GL}_2(\mathbb Q_p)\) of conductor \(p^m\), \(\dim \pi_p^{K_0(p^n)}=0\) for \(n<m\) and \(\dim \pi_p^{K_0(p^n)}=n-m+1\) for \(n\ge m\).

**Theorem B.** For every prime \(p\) and every \(n\ge1\),
\[
\varphi(p^n)=(p-1)p^{n-1}\ \ge\ n+1
\]
except at \((p,n)=(2,1)\) and \((2,2)\), where \(\varphi(2)=1<2\) and \(\varphi(4)=2<3\); equality holds exactly at \((p,n)=(2,3)\) and \((3,1)\), and strict inequality holds otherwise. In particular
\[
\frac{\varphi(p^n)}{n+1}\longrightarrow+\infty\qquad(n\to\infty).
\]
Consequently the \(n\)-th shell of the p-adic compact-circle Laplacian (dimension \(\varphi(p^n)\)) cannot be identified with the \(K_0(p^n)\)-invariant space of any irreducible generic \(\mathrm{GL}_2(\mathbb Q_p)\) representation (dimension \(\le n+1\)); for large \(n\) the mismatch is exponential.

*Proof.* The elementary inequality is checked directly: for \(p=2\), \(\varphi(2^n)=2^{n-1}\) equals \(n+1\) at \(n=3\), is smaller at \(n=1,2\), and is strictly larger for \(n\ge4\); for \(p=3\), \(\varphi(3^n)=2\cdot3^{n-1}\) equals \(n+1\) only at \(n=1\) and is strictly larger for \(n\ge2\); for \(p\ge5\), \(\varphi(p^n)=(p-1)p^{n-1}>n+1\) for all \(n\ge1\). The representation-theoretic statement is immediate from the displayed dimension formula. ∎

The table in `checks.txt` §E records \(\varphi(p^n)\), \(n+1\), and the comparison for \(p=2,3,5,7\), \(n\le7\).

### 2.5 Archimedean and additive remarks

* At the archimedean place, the local factor of a \(\mathrm{GL}_2\) automorphic \(L\)-function is a product of gamma factors \(\Gamma_{\mathbb R}(s+a)\), not the circle zeta \(2R^{2s}\zeta(2s)\). The circle zeta is a global Euler product over \(p\), not a local archimedean factor.
* For the additive quotient \(\mathbb A_{\mathbb Q}/\mathbb Q\), the product formula makes every product-formula kinetic symbol scalar (dossier, swarm `smxveokvc` m5/m8); this is the additive counterpart of the shift obstruction of Lemma 2.1: the p-adic circle local factors carry a shift \(w\leftrightarrow w-1\) that has no product-formula-compatible global analogue.

---

## 3. Global higher-rank spectral zeta

### 3.1 Standard automorphic inputs

We state explicitly the standard facts used below; they are standard theorems of the spectral theory of automorphic forms (Iwaniec, *Spectral Methods in Automorphic Forms*, Chapters 1, 3, 10--15; Hejhal, *The Selberg Trace Formula for PSL(2,R)*).

**(S1) Spectral decomposition for \(SL_2(\mathbb Z)\backslash\mathbb H\).** The Laplace operator \(\Delta=-y^2(\partial_x^2+\partial_y^2)\) is self-adjoint on \(L^2(SL_2(\mathbb Z)\backslash\mathbb H,d\mu)\). Its spectrum consists of the constant zero mode \(\lambda_0=0\), a discrete (cuspidal) sequence \(0<\lambda_1\le\lambda_2\le\cdots\to\infty\) with \(\lambda_j=\frac14+t_j^2\), \(t_j>0\), and the continuous half-line \([\frac14,\infty)\). Every \(F\in L^2\) has the expansion
\[
F(z)=\sum_{j\ge0}\langle F,u_j\rangle u_j(z)
+\frac{1}{4\pi}\int_{-\infty}^{\infty}\langle F,E(\cdot,\tfrac12+ir)\rangle\,E(z,\tfrac12+ir)\,dr,
\]
where \(\{u_j\}_{j\ge0}\) is an orthonormal basis of Maass forms (including the constant function), and the Eisenstein series
\[
E(z,s)=\sum_{\Gamma_\infty\backslash\Gamma}\operatorname{Im}(\gamma z)^s
\]
has constant term
\[
E(z,s)=y^s+\varphi(s)y^{1-s}+\text{rapidly decaying terms},
\qquad
\varphi(s)=\frac{\Lambda(2s-1)}{\Lambda(2s)},
\quad
\Lambda(s)=\pi^{-s/2}\Gamma(s/2)\zeta(s).
\]
The scattering matrix satisfies \(\varphi(s)\varphi(1-s)=1\), so \(|\varphi(\frac12+ir)|=1\) for \(r\in\mathbb R\).

**(S2) Plancherel measure of the continuous spectrum.** The coefficient \(\frac{1}{4\pi}dr\) in (S1) is the exact Plancherel measure; equivalently, in the eigenvalue variable \(\lambda=\frac14+r^2\),
\[
d\mu_E(\lambda)=\frac{d\lambda}{4\pi\sqrt{\lambda-\frac14}},\qquad \lambda>\frac14.
\]
This is the standard normalization in which the truncated Eisenstein inner product grows like \(2\log T\) and \(\langle E(\frac12+ir),E(\frac12+ir')\rangle=4\pi\delta(r-r')\); see the references in the ledger. The constant is fixed by the Maaß--Selberg relation: for the truncated fundamental domain \(F_T=\{|x|\le\frac12,\ |z|\ge1,\ y\le T\}\), unfolding gives
\[
\int_{F_T}|E(z,\tfrac12+ir)|^2d\mu(z)
=2\log T+\frac{\varphi(\frac12+ir)T^{-2ir}}{-2ir}
+\frac{\varphi(\frac12-ir)T^{2ir}}{2ir}+o(1)
=2\log T+O(1)
\]
uniformly in \(r\) (with the \(r=0\) case by continuity). Comparing with the Plancherel expansion in (S1) and the formal normalization \(\langle E(\frac12+ir),E(\frac12+ir')\rangle=4\pi\delta(r-r')\) yields the measure \(\frac{dr}{4\pi}\).

**(S3) Selberg's Weyl law.** For \(SL_2(\mathbb Z)\backslash\mathbb H\) of hyperbolic area \(|\mathbb F|=\pi/3\),
\[
N_{\rm cusp}(T):=\#\{j\ge1:t_j\le T\}
=\frac{|\mathbb F|}{4\pi}T^2+O(T\log T)
=\frac{T^2}{12}+O(T\log T).
\]

These are the only external inputs; all computations below are explicit.

### 3.2 Theorem C (Eisenstein spectral zeta and heat trace)

**Theorem C.** Let
\[
Z_E(s):=\int\sigma(\Delta|_{\rm cont})^{-s}\,d\mu_E
=\frac{1}{4\pi}\int_{-\infty}^{\infty}\Bigl(\frac14+r^2\Bigr)^{-s}\,dr .
\]
Then for \(\Re s>\frac12\),
\[
Z_E(s)=\frac{2^{2s-3}}{\sqrt\pi}\,\frac{\Gamma(s-\frac12)}{\Gamma(s)}.
\]
It extends meromorphically to \(\mathbb C\) with simple poles at \(s=\frac12-n\), \(n=0,1,2,\ldots\), and
\[
\operatorname{Res}_{s=1/2}Z_E(s)=\frac{1}{4\pi},
\qquad
Z_E(0)=0,
\qquad
Z_E(n)\in\mathbb Q\ \ (n=1,2,\ldots).
\]
The continuous heat trace is exactly
\[
\Theta_E(t):=\frac{1}{4\pi}\int_{-\infty}^{\infty}e^{-t(1/4+r^2)}\,dr
=\frac{e^{-t/4}}{4\sqrt{\pi t}},\qquad t>0.
\]

*Proof.* For \(\Re s>\frac12\),
\[
\int_{\mathbb R}\Bigl(\frac14+r^2\Bigr)^{-s}dr
=\Bigl(\frac14\Bigr)^{\frac12-s}\int_{\mathbb R}(1+u^2)^{-s}du
=2^{2s-1}\sqrt\pi\,\frac{\Gamma(s-\frac12)}{\Gamma(s)},
\]
using the standard integral \(\int_{\mathbb R}(1+u^2)^{-s}du=\sqrt\pi\,\Gamma(s-\frac12)/\Gamma(s)\) (substitute \(u=\tan\theta\) or use the beta integral). Multiplying by \(\frac1{4\pi}=2^{-2}\pi^{-1}\) gives \(2^{2s-3}\pi^{-1/2}\Gamma(s-\frac12)/\Gamma(s)\). The pole structure follows from \(\Gamma(s-\frac12)\) (simple poles at \(s=\frac12-n\)) and \(\Gamma(s)\) (no zeros); at \(s=\frac12\), \(\Gamma(s-\frac12)\sim1/(s-\frac12)\), \(\Gamma(\frac12)=\sqrt\pi\), \(2^{2\cdot\frac12-3}=2^{-2}=\frac14\), so the residue is \(\frac{1}{4\pi}\). At \(s=0\), \(1/\Gamma(0)=0\) kills the finite \(\Gamma(-\frac12)\). The heat trace is
\[
\Theta_E(t)=\frac{1}{4\pi}e^{-t/4}\int_{\mathbb R}e^{-tr^2}dr
=\frac{1}{4\pi}e^{-t/4}\sqrt{\frac{\pi}{t}}
=\frac{e^{-t/4}}{4\sqrt{\pi t}}. \qquad\square
\]
Numerical checks of the closed form against the integral at \(s=1.5,2,2.7,3\) are in `checks.txt` §A (agreement to \(10^{-40}\)).

### 3.3 Theorem D (cuspidal spectral zeta) and Theorem E (polar comparison)

**Theorem D.** Let \(Z_{\rm cusp}(s)=\sum_{j\ge1}\lambda_j^{-s}\), \(\lambda_j=\frac14+t_j^2\). Then \(Z_{\rm cusp}(s)\) converges absolutely for \(\Re s>1\) and has a simple pole at \(s=1\) with residue
\[
\operatorname{Res}_{s=1}Z_{\rm cusp}(s)=\frac{|\mathbb F|}{4\pi}=\frac1{12}.
\]

*Proof (from (S3)).* By (S3), \(dN_{\rm cusp}(T)=\frac{T^2}{12}+O(T\log T)\). Summation by parts (Stieltjes integral) gives, for \(\Re s>1\),
\[
Z_{\rm cusp}(s)=\int_0^\infty\Bigl(\frac14+t^2\Bigr)^{-s}dN_{\rm cusp}(t).
\]
The leading term \(\frac{T^2}{12}\) contributes
\[
\int_0^\infty\Bigl(\frac14+t^2\Bigr)^{-s}\frac{2t}{12}dt
=\frac16\int_0^\infty\Bigl(\frac14+t^2\Bigr)^{-s}t\,dt
=\frac1{12}\int_{1/4}^\infty \lambda^{-s}d\lambda
=\frac1{12(s-1)}\qquad(\Re s>1),
\]
while the error \(O(T\log T)\) contributes a holomorphic function for \(\Re s>\frac12\) (split at \(T=1\) and integrate by parts once). Thus \(Z_{\rm cusp}(s)=\frac{1}{12(s-1)}+O(1)\) near \(s=1\). ∎

**Theorem E (polar comparison).** The five models have the following polar data:
\[
\begin{array}{c|c|c|c}
\text{model} & \text{zeta} & \text{rightmost pole} & \text{residue / behaviour}\\
\hline
\text{archimedean circle }S^1(L) & 2R^{2s}\zeta(2s) & s=\frac12 & R\\
\text{p-adic circle }L\mathbb Z_p & \dfrac{(p-1)|L|_p^{\alpha s}}{p^{\alpha s}-p} & \Re s=\frac1\alpha & \dfrac{(p-1)|L|_p}{p\alpha\log p}\ \text{(each pole)}\\
C_{\mathbb Q}^1\text{ abelian} & R^{2s}\Bigl(\dfrac{\zeta(2s-1)}{\zeta(2s)^2}-1\Bigr) & s=1 & \dfrac{R^2}{2\zeta(2)^2}\ \text{(regular at }s=\frac12,\text{ value }-R\text{)}\\
\mathrm{GL}_2\text{ Eisenstein} & \dfrac{2^{2s-3}}{\sqrt\pi}\dfrac{\Gamma(s-1/2)}{\Gamma(s)} & s=\frac12 & \dfrac{1}{4\pi}\\
\mathrm{GL}_2\text{ cuspidal} & \sum_{j\ge1}\lambda_j^{-s} & s=1 & \dfrac1{12}
\end{array}
\]
In particular:
* The archimedean circle and the GL₂ Eisenstein continuum both have a simple pole at \(s=\frac12\); their residues \(R\) and \(\frac{1}{4\pi}\) agree when \(R=\frac{1}{4\pi}\) (circle length \(L=2\pi R=\frac12\)).
* The abelian \(C_{\mathbb Q}^1\) zeta is **regular** at \(s=\frac12\) (value \(-R\)) and has its rightmost pole at \(s=1\), whereas the GL₂ continuous zeta has a **pole** at \(s=\frac12\) and the GL₂ cuspidal zeta has a pole at \(s=1\). The higher-rank spectrum has therefore two independent polar invariants and cannot be a single Euler product of p-adic circle factors with a single exponent \(\alpha\) (whose poles would all lie on the line \(\Re s=1/\alpha\) with imaginary period \(2\pi/(\alpha\log p)\)).
* The p-adic circle poles lie on the single vertical line \(\Re s=1/\alpha\) with imaginary period \(2\pi/(\alpha\log p)\); the archimedean and GL₂ poles are on the real axis (or at zeros of \(\zeta\)/Selberg zeta for the global zetas). This mismatch is the global counterpart of Theorem A.

### 3.4 Theorem F (scattering--abelianization identity)

**Theorem F.** For every \(s\) where the factors are defined and every \(R>0\),
\[
Z_\infty(s)\Bigl(1+\frac{Z_R^{ab}(s)}{R^{2s}}\Bigr)
=
2R^{2s}\,\frac{\Gamma(s)}{\sqrt\pi\,\Gamma\!\left(\frac{2s-1}{2}\right)}\,\varphi(s),
\qquad
\varphi(s)=\frac{\Lambda(2s-1)}{\Lambda(2s)}.
\]

*Proof.* Using the definition \(\Lambda(s)=\pi^{-s/2}\Gamma(s/2)\zeta(s)\), we have
\[
\varphi(s)
=\frac{\pi^{-(2s-1)/2}\Gamma((2s-1)/2)\zeta(2s-1)}
       {\pi^{-s}\Gamma(s)\zeta(2s)}
=\pi^{1/2}\frac{\Gamma(\frac{2s-1}{2})}{\Gamma(s)}
 \frac{\zeta(2s-1)}{\zeta(2s)}.
\]
Hence
\[
\frac{\zeta(2s-1)}{\zeta(2s)}
=\frac{\Gamma(s)}{\pi^{1/2}\Gamma(\frac{2s-1}{2})}\,\varphi(s),
\]
and multiplying by \(2R^{2s}\zeta(2s)^{-1}\) gives
\[
2R^{2s}\frac{\zeta(2s-1)}{\zeta(2s)}
=2R^{2s}\frac{\Gamma(s)}{\sqrt\pi\,\Gamma(\frac{2s-1}{2})}\,\varphi(s).
\]
The left side is
\[
2R^{2s}\zeta(2s)\cdot\frac{\zeta(2s-1)}{\zeta(2s)^2}
=Z_\infty(s)\Bigl(1+\frac{Z_R^{ab}(s)}{R^{2s}}\Bigr),
\]
because \(Z_\infty(s)=2R^{2s}\zeta(2s)\) and \(1+Z_R^{ab}(s)/R^{2s}=\zeta(2s-1)/\zeta(2s)^2\). ∎

The identity is checked numerically at \((s,R)=(2.3,1.7)\) and \((3.7,0.6)\) in `checks.txt` §F; the difference is \(<10^{-39}\).

**Interpretation.** The GL₂ Eisenstein/scattering determinant (the scattering matrix \(\varphi\)) is exactly the abelian \(C_{\mathbb Q}^1\) KK zeta divided by the archimedean circle Euler product \(\zeta(2s)\), up to the elementary gamma factor \(\Gamma(s)/(\sqrt\pi\Gamma(\frac{2s-1}{2}))\). Thus:
* the **abelian** part of higher-rank adelic KK is the \(C_{\mathbb Q}^1\) tower of swarm `smxvenfuf` m3;
* the **archimedean circle** factor \(\zeta(2s)\) appears as the denominator of the abelian zeta and as the trivial-character Euler product;
* the genuinely **non-abelian** content of GL₂ is the cuspidal discrete spectrum, which is absent from Theorem F and has its own Weyl law (Theorem D).

---

## 4. What a global adelic framework can and cannot achieve

### 4.1 Positive statements

1. **Abelian unification is exact.** On \(C_{\mathbb Q}^1\) the dual group is the group of primitive Dirichlet characters, the momentum is the conductor, and the spectral zeta is \(Z_R^{ab}(s)=R^{2s}(\zeta(2s-1)/\zeta(2s)^2-1)\) (dossier `smxvenfuf` m3). The archimedean circle zeta \(Z_\infty(s)=2R^{2s}\zeta(2s)\) is the Euler product of the trivial character; the p-adic compact circles are separate local geometric models whose shell multiplicities are \(\varphi(p^n)\).
2. **The higher-rank Eisenstein/scattering sector recovers the abelian data exactly.** Theorem F identifies the GL₂ scattering matrix \(\varphi(s)=\Lambda(2s-1)/\Lambda(2s)\) with the ratio of the abelian \(C_{\mathbb Q}^1\) zeta and the archimedean circle zeta, up to explicit gamma factors. Thus the abelian \(C_{\mathbb Q}^1\) and archimedean circle languages are not lost in the higher-rank framework; they sit in the constant term/Eisenstein sector.
3. **Local p-adic circle zetas are ratios of shifted abelian local factors.** Lemma 2.1 gives \(E_p(w)=\zeta_p(w-1)/\zeta_p(w)\); the p-adic compact-circle KK tower is a quotient of two GL₁ local factors at arguments \(w-1\) and \(w\). This is the exact local Tate/abelian statement that survives in the higher-rank comparison.
4. **Renormalized products of p-adic circle zetas match abelian Euler products.** As recorded in the dossier (swarm `smxvenfuf` m2) and proved in the current swarm's direction d3/m3 (finding f1), the vacuum-added unit factors satisfy the Euler product identity over \(p\) (for \(\Re w>2\), \(\prod_p E_p(w)=\zeta(w-1)/\zeta(w)\)); the present report does not duplicate that computation but records that its local factors are the \(E_p\) of Lemma 2.1.

### 4.2 No-go theorems

1. **No GL₂ local-factor realization of p-adic circles (Theorem A).** No p-adic compact-circle local zeta \(\zeta_{\alpha,p}\) and no vacuum-added \(E_p\) can be a local \(L\)-factor, or a finite product/quotient of local \(L\)-factors at the same spectral parameter, of irreducible unitary representations of \(\mathrm{GL}_2(\mathbb Q_p)\). The obstruction is the pole of \(E_p\) at \(|v|=p^{-1}<p^{-1/2}\), the zeros of \(E_p\) at \(|v|=1\) (local \(L\)-factors are zero-free), and the \(v\to0\) behaviour \(0\) of \(\zeta_{\alpha,p}\) versus \(1\) of local \(L\)-factors.
2. **No multiplicity realization (Theorem B).** The level-\(n\) p-adic circle shell has dimension \(\varphi(p^n)=(p-1)p^{n-1}\), while the \(K_0(p^n)\)-invariants of any irreducible generic \(\mathrm{GL}_2(\mathbb Q_p)\) representation have dimension at most \(n+1\) (Casselman). The mismatch is exponential.
3. **Global polar mismatch (Theorem E).** The GL₂ spectrum has continuous spectrum with simple pole at \(s=\frac12\) of residue \(1/(4\pi)\) and cuspidal spectrum with simple pole at \(s=1\) of residue \(1/12\); the p-adic circle zetas have their poles on \(\Re s=1/\alpha\) with imaginary period \(2\pi/(\alpha\log p)\). No Euler product of p-adic circle zetas can reproduce the two independent polar invariants of the higher-rank spectrum, and no single GL₂ automorphic \(L\)-function can have all its local factors equal to p-adic circle KK zetas.
4. **Archimedean local-factor mismatch.** The archimedean local factor of a GL₂ automorphic \(L\)-function is a gamma factor, not \(2R^{2s}\zeta(2s)\); the latter is a global Euler product over \(p\). Thus the archimedean circle zeta also cannot be a local factor in the automorphic sense; it is a global Dirichlet series whose Euler factors are the numbers \((1-p^{-2s})^{-1}\).
5. **Only one-dimensional automorphic representations are characters \(\chi\circ\det\).** Their local \(L\)-factors are degree one and zero-free, hence cannot equal \(E_p\) (which has zeros) or \(\zeta_{\alpha,p}\) (which tends to \(0\) as \(\Re s\to+\infty\) while a normalized character local factor tends to \(1\)).

### 4.3 The precise sense of the answer

A single rigorous global adelic framework that contains the archimedean circle and the p-adic/abelian local models can be formulated in two inequivalent ways:

* **Abelian/GL₁ framework (works).** The adelic group \(C_{\mathbb Q}^1\) has dual group of primitive Hecke characters, spectral zeta \(R^{2s}(\zeta(2s-1)/\zeta(2s)^2-1)\), and scattering/constant-term ratio \(\zeta(2s-1)/\zeta(2s)\); the archimedean circle zeta is the Euler product \(\zeta(2s)\). The p-adic compact-circle local zetas are local geometric series \(E_p(w)=\zeta_p(w-1)/\zeta_p(w)\) whose renormalized product over \(p\) recovers the abelian Euler product.
* **Higher-rank/GL₂ framework (works only in the Eisenstein sector).** The GL₂ automorphic spectrum contains the abelian \(C_{\mathbb Q}^1\) and archimedean circle data exactly through its scattering matrix (Theorem F), but its local components are unitary automorphic local \(L\)-factors (Satake parameters \(|\beta_j|\le p^{1/2}\), zero-free) and its spectrum has a genuine non-abelian cuspidal part with Weyl law \(N_{\rm cusp}(T)\sim T^2/12\). It **cannot** contain the p-adic compact-circle KK local factors as local components (Theorem A) or level multiplicities (Theorem B), and its spectral zeta is not an Euler product of local circle zetas (Theorem E).

Thus "adelic unification" is possible at the level of the abelianized/Eisenstein scattering determinant, but the p-adic compact-circle KK towers are obstructions to any higher-rank automorphic unification: they are shifted abelian local ratios, not automorphic local factors of \(\mathrm{GL}_2\).

### 4.4 Where the prime-restricted archimedean tower sits

The prime-restricted archimedean circle tower has spectral zeta
\[
Z_P(s)=2R^{2s}P(2s),\qquad P(w)=\sum_{p}p^{-w}.
\]
As recorded in the dossier (item 5 and `results/kk_findings/primetower_deep_dive/report.md`, `results/prime_tower_deep_dive.md`), \(P(w)\) has a natural boundary \(\Re w=0\), with singularities at \(w=1/k\) and \(w=\rho/k\) (\(k\) squarefree, \(\rho\) a nontrivial zero of \(\zeta\)), and a zero-free half-plane \(\Re s\ge\sigma_*\). In the present higher-rank framework its status is as follows.

* \(P(2s)=\sum_p p^{-2s}\) is a **sum over places**, not an Euler product over places. It is the prime side of the explicit formula: the Möbius--logarithm identity
  \[
  P(w)=\sum_{k\ge1}\frac{\mu(k)}{k}\log\zeta(kw)
  \]
  exhibits its singularities as the union of the singularity sets of \(\log\zeta(kw)\).
* Every local factor in the GL\(_2\) automorphic framework (and in the abelian \(C_{\mathbb Q}^1\) framework) is a function of a single place \(p\) multiplied in an Euler product over \(p\). The resulting GL\(_2\) spectral zeta components are meromorphic on \(\mathbb C\): the Eisenstein part is the explicit gamma ratio of Theorem C, and the cuspidal part is a logarithmic derivative of the Selberg zeta, which is entire of order \(2\) for \(SL_2(\mathbb Z)\) (standard). By contrast \(P(w)\) has the natural boundary \(\Re w=0\) (and \(P(2s)\) the natural boundary \(\Re s=0\)).
* Consequently the prime-restricted tower \(2R^{2s}P(2s)\) cannot be realized as the spectral zeta of a GL\(_2\) (or abelian) automorphic quotient, nor as a finite product/quotient of local automorphic factors: it has a natural boundary that the automorphic zeta components do not have. It is the generating function of the prime-weighted explicit-formula distribution, and its natural boundary is the analytic shadow of the fact that restricting the archimedean momentum lattice \(k\in\mathbb Z\) to the primes breaks the multiplicativity of the Euler product.

The archimedean circle itself, \(2R^{2s}\zeta(2s)\), is the \(k\)-sum over all nonzero integers and therefore *is* an Euler product; this is why it unifies with the abelian \(C_{\mathbb Q}^1\) and Eisenstein scattering data (Theorem F), while its prime-restricted version does not.

### 4.5 Failed approaches and corrections

* **Wrong spectral density.** A first attempt used \(-\varphi'/\varphi(\frac12+ir)\) (the derivative of the scattering phase) as the density of the continuous spectrum. This function changes sign (it is negative near \(r=0\) and positive for large \(|r|\), and vanishes at the points where the scattering phase reverses), so it cannot be a spectral measure. The correct density is the constant Plancherel measure \(\frac{dr}{4\pi}\) of (S1)--(S2); the scattering phase derivative enters the truncated Eisenstein inner product, not the spectral measure. Correcting this removed an apparent double pole of the Eisenstein zeta at \(s=\frac12\); the true Eisenstein zeta has a simple pole there with residue \(\frac{1}{4\pi}\) (Theorem C).
* **Per-factor shifts.** Trying to identify \(E_p\) with a single GL\(_2\) local factor after a shift \(s\mapsto s+d\) fails because \(E_p\) has zeros and local \(L\)-factors are zero-free; allowing a different shift for numerator and denominator produces quotients such as \(E_p(s+\frac12)\), but such per-factor shifts are incompatible with a single global automorphic \(L\)-function normalization (Remark 2.2.1).
* **Twisting by Dirichlet characters / Hecke packaging.** Twisting the p-adic circle zeta by a Dirichlet character \(\chi\) replaces \(p\) by \(\chi(p)\), which has modulus \(1\) at unramified primes; the pole at \(|v|=1/p\) and the zero at \(|v|=1\) are unchanged, so the local obstruction of Theorem A persists. (This direction was also judged to duplicate the current swarm's restricted-product program d1.)
* **Connes/Weil trace formula on adele class quotients.** A distributional trace identity on \(\mathbb A_{\mathbb Q}/\mathbb Q\) overlaps the product-formula/finite-level program of dossier direction d3, and the additive product-formula mass theorem is already treated by swarm `smxveokvc` m5/m8; it was therefore not pursued here beyond the comparison of §4.4.
* **Number-field or weight-family generalizations.** Replacing \(\mathbb Q\) by a number field \(K\) or introducing place-dependent weights \(c_p\) in the character eigenvalues was judged to be a variant of current-swarm directions d1/d3; the local obstruction of §2 is already normalization-invariant and does not need those extensions.

---

## 5. Numerical and symbolic certification

The script [`checks.py`](checks.py) produces [`checks.txt`](checks.txt) (mpmath at 40 decimal digits; symbolic checks with SymPy). Summary of checks:

1. **Constants and Eisenstein zeta (§A).**
   \[
   \frac1{12}=0.083333\ldots,\quad
   \frac1{4\pi}=0.07957747154594766788\ldots,\quad
   \frac1{4\sqrt\pi}=0.14104739588693907173\ldots
   \]
   The closed form \(Z_E(s)=2^{2s-3}\pi^{-1/2}\Gamma(s-\frac12)/\Gamma(s)\) agrees with the numerical integral \(\frac1{4\pi}\int_{\mathbb R}(\frac14+r^2)^{-s}dr\) to \(<10^{-40}\) at \(s=1.5,2,2.7,3\). In particular \(Z_E(1.5)=2/\pi\), \(Z_E(2)=1\), \(Z_E(3)=3\).
2. **Plancherel heat trace (§B).** Values of \(\Theta_E(t)=e^{-t/4}/(4\sqrt{\pi t})\) at \(t=0.1,0.01,0.001,1\) are recorded.
3. **Local factor identity (§C).** \(E_p(w)=\zeta_p(w-1)/\zeta_p(w)\) is verified to \(<10^{-40}\) at \(p=2,3,5\) and \(w=2.3\), \(w=1.7+3i\).
4. **Local obstruction (§D).** Symbolic computation verifies the zero \(v=1\) and pole \(v=1/p\) of \(E_p\); the equation \(E_p=(1-\beta v)^{-1}\) has only a \(v\)-dependent solution \(\beta=(1-p)/(v-1)\), not a constant; and the limits \(v\to0\) are \(0\) for \(\zeta_{\alpha,p}\), \(1\) for \(E_p\) and for every local \(L\)-factor.
5. **Coefficient growth and multiplicity table (§E).** For \(p=2,3,5,7\), \(n=1,\ldots,7\), the table compares \(\varphi(p^n)=(p-1)p^{n-1}\), \((n+1)p^{n/2}\), and \(n+1\).
6. **Scattering identity (§F).** The identity of Theorem F is verified at \((s,R)=(2.3,1.7)\) and \((3.7,0.6)\) with absolute difference \(<10^{-39}\).
7. **Polar data (§G).** Residues and pole locations listed; \(\zeta(2)=1.64493406684822643647\ldots\), \(1/(2\zeta(2)^2)=0.18478768058431803340\ldots\).

The numerical integrations use mpmath's adaptive quadrature and 40-digit arithmetic; they are reproducible by `python3 checks.py`. They are numerical checks, not interval certificates; the proofs of Theorems A--F are analytic and independent of them.

---

## 6. Ledger

| Item | Status |
|---|---|
| Lemma 2.1: \(E_p(w)=(1-p^{-w})/(1-p^{1-w})=\zeta_p(w-1)/\zeta_p(w)\), zero/pole in \(v\)-plane | proved |
| Lemma 2.2: Satake window for unitary \(\mathrm{GL}_2(\mathbb Q_p)\) local \(L\)-factors | standard input (unitary dual classification; proof sketch given) |
| Theorem A: no p-adic circle local factor (or finite product/quotient) equals a unitary GL₂ local factor | proved |
| Theorem B: multiplicity/newvector obstruction \(\varphi(p^n)\) vs \(n+1\) | proved (using Casselman's newvector theorem as standard input) |
| Theorem C: Eisenstein spectral zeta \(Z_E(s)=2^{2s-3}\pi^{-1/2}\Gamma(s-\frac12)/\Gamma(s)\), \(\operatorname{Res}_{1/2}=1/(4\pi)\), \(\Theta_E(t)=e^{-t/4}/(4\sqrt{\pi t})\) | proved (from Plancherel measure) |
| Theorem D: cuspidal zeta pole at \(s=1\), residue \(1/12\) | proved (from Selberg Weyl law, standard input) |
| Theorem E: polar comparison of archimedean, p-adic, \(C_{\mathbb Q}^1\), GL₂ continuous and cuspidal zetas | proved |
| Theorem F: scattering--abelianization identity \(Z_\infty(1+Z_R^{ab}/R^{2s})=2R^{2s}\Gamma(s)/(\sqrt\pi\Gamma(\frac{2s-1}{2}))\varphi(s)\) | proved |
| Numerical/symbolic checks of §§A--G | computed (`checks.py`, `checks.txt`) |
| Selberg spectral decomposition, Plancherel measure \(\frac{dr}{4\pi}\), scattering matrix \(\varphi=\Lambda(2s-1)/\Lambda(2s)\), Weyl law \(N_{\rm cusp}(T)\sim T^2/12\), Casselman dimension formula, unitary dual of \(\mathrm{GL}_2(\mathbb Q_p)\) | standard inputs explicitly stated in §3.1 and §2.2 |
| Higher-rank Arthur--Selberg spectral zeta for \(\mathrm{GL}_n\), \(n\ge3\), and conductor-aspect Weyl laws | open (not needed here) |
| Prime-restricted archimedean tower \(2R^{2s}P(2s)\) | cited from dossier; located as prime-side sum, incompatible with Euler-product/automorphic zeta (§4.4) |

---

## References (dossier, read-only)

* Swarm `smxvenfuf` m2: p-adic Kaluza--Klein theory on the compact p-adic circle, `.ultramath/smxvenfuf/m2/report.md`.
* Swarm `smxvenfuf` m3: multiplicative adelic Kaluza--Klein theory, `.ultramath/smxvenfuf/m3/report.md`.
* Swarm `smxvenfuf` m4: p-adic KK with polynomial momentum dispersion, `.ultramath/smxvenfuf/m4/report.md`.
* Swarm `smxveokvc` m5/m8: additive adelic KK and product-formula mass theorem, `.ultramath/smxveokvc/m5/report.md`, `.ultramath/smxveokvc/m8/report.md`.
* Swarm `smxvday9w` m2: p-adic and adelic structure of the prime-restricted KK tower, `.ultramath/smxvday9w/m2/report.md`.
* `results/kk_findings/primetower_deep_dive/report.md`, `results/prime_tower_deep_dive.md`, `results/padic_prime_zeta_note.md`, `results/padic_kk_paper.tex`.

