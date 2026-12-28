# Correction passes — item statements of B02-10, B08-01, B05-04 and B03-31 (27 Dec 2026)

After the tier-1 proofcheck funnel (`results/funnel_tier1/VERDICT.md`), the flagged item statements in
`results/census/B02_items.tsv` (idx 10) and `B08_items.tsv` (idx 1) were patched to the corrected
statements below (lengths stay within the 400-character limit; classes and counts are unchanged).
`B02_CANDIDATE_NEW_ITEMS.pdf`, `B08_CANDIDATE_NEW_ITEMS.pdf` and `ALL_CANDIDATE_NEW_ITEMS.pdf` were rebuilt.

## B02 (idx 10)

### Theorem 2.2 — `10`

- **before:** For locally constant f on Z_p, the scale-invariant Laplacian D^α equals B^α f+(I-P_0)f, where B^α is the ball Vladimirov operator. B^α is nonnegative with kernel the constants and eigenvalues p^{αj}-1 of multiplicity φ(p^j); for the zero-extension f̃ to Q_p, D^α f=p^α D^α_{Q_p}f̃-P_0f.
- **after:** For locally constant f on Z_p, the scale-invariant Laplacian D^α equals B^α f+(I-P_0)f, where B^α is the ball Vladimirov operator. B^α is nonnegative with kernel the constants and eigenvalues p^{αj}-1 of multiplicity φ(p^j); for the zero-extension f̃ to Q_p, D^α f=p^α D^α_{Q_p}f̃-P_0f (D^α_{Q_p} with prefactor 1/Γ_p(-α)).

### Theorem 4.1 — `10`

- **before:** For Re s>1/α, ζ_D(s)=Σ_{j≥1}φ(p^j)p^{-αjs}=(p-1)/(p^{αs}-p) is meromorphic with simple poles s_k=(1+2πik/log p)/α (k∈Z), all with residue R=(1-p^{-1})/(α log p), no zeros, and periodicity in Im s. There is no functional equation; det_ζ D^α=p^{α/(p-1)} and the regularised Casimir energy at α=2 is -p/(2(p+1)).
- **after:** For Re s>1/α, ζ_D(s)=Σ_{j≥1}φ(p^j)p^{-αjs}=(p-1)/(p^{αs}-p) is meromorphic with simple poles s_k=(1+2πik/log p)/α (k∈Z), all with residue R=(1-p^{-1})/(α log p), no zeros, and periodicity in Im s. It satisfies the reflection ζ_D(2/α-s)=-p^{αs-1}ζ_D(s) (there is no s↔1/2-s symmetry); det_ζ D^α=p^{α/(p-1)} and the regularised Casimir energy at α=2 is -p/(2(p+1)).

### Theorem 6.1 — `10`

- **before:** For u in Q_p or C_p, as n→∞ the Ihara zeta Z_{C_{p^n}}(u)=(1-u^{p^n})^{-2} tends to 1 for |u|_p<1. For p odd and u∈Z_p^× with Teichmüller lift ω(u)≠1 it tends to (1-ω(u))^{-2}; it diverges when ω(u)=1 and for every u∈Z_2^×. The boundary values are discontinuous and no analytic profinite Ihara zeta extends them.
- **after:** For u∈Q_p, as n→∞ the Ihara zeta Z_{C_{p^n}}(u)=(1-u^{p^n})^{-2} tends to 1 for |u|_p<1 and to 0 for |u|_p>1; for p odd, u∈Z_p^× with Teichmüller lift ω(u)≠1, it tends to (1-ω(u))^{-2}; it diverges when ω(u)=1 and for every u∈Z_2^×. Boundary values are discontinuous and no analytic profinite Ihara zeta extends them. (For C_p units outside Q_p the limit can fail, e.g. ζ3 at p=2.)

### Theorem 7.4 — `10`

- **before:** Let ℓ be odd and B≡1 mod ℓ, with δ=v_ℓ(1-B)≥1 and γ=v_ℓ(c). The pole t_0=log_ℓ(B)/c of F_r(t)=(p-1)/(p^{αr}e^{ct}-p) has v_ℓ(t_0)=δ-γ: if δ>γ the first Newton slope is γ-δ<0; if δ=γ the pole is on the unit circle and the first slope is 0; if δ<γ the pole is outside the closed unit disc, all slopes are ≥0 and the first slope depends on Eulerian values A_n(B).
- **after:** Let ℓ be odd, B≡1 mod ℓ, B≠1, δ=v_ℓ(1-B)≥1 and γ=v_ℓ(c). The pole t_0=log_ℓ(B)/c of F_r(t)=(p-1)/(p^{αr}e^{ct}-p) has v_ℓ(t_0)=δ-γ; the first Newton slope is γ-δ in all three cases (δ>γ: <0; δ=γ: 0; δ<γ: >0), with v_ℓ(a_n)-v_ℓ(a_0)=n(γ-δ) for odd ℓ. (B=1 gives a pole at 0, so no Taylor series.)

### Result 1 — `10`

- **before:** Sharp obstructions: there is no continuous p-adic radius (the spectrum depends only on v_p(R)); the naive cycle Laplacian has Newton slopes 2/φ(p^m) accumulating at 0 and eigenvalues approaching |λ|_p=1; the finite-level zetas do not converge ℓ-adically; and the heat trace has persistent log-periodic oscillations rather than a single power asymptotic.
- **after:** Sharp obstructions: there is no continuous p-adic radius (the spectrum depends only on v_p(R)); the naive cycle Laplacian has root valuations 2/φ(p^m) (Newton slopes -2/φ(p^m)) accumulating at 0 and eigenvalues approaching |λ|_p=1 (dense in [0,4]); the finite-level zetas do not converge ℓ-adically; and the heat trace has persistent log-periodic oscillations rather than a single power asymptotic.

## B08 (idx 1)

### Theorem 1.1 — `1`

- **before:** For every finite torus, parameters and symmetric strain η, the τ-derivative at 0 of E_{μ_{ε,M,τη}}[F] equals -∑_{i,j} η^{ij} Cov_{μ}(F, Q_{ij}), where Q_{ij} is the integrated lattice stress; in particular d/dτ log Z = -∑ η^{ij}⟨Q_{ij}⟩.
- **after:** For every finite torus, parameters and symmetric strain η, the τ-derivative at 0 of E_{μ_{ε,M,τη}}[F] equals -∑_{i,j} η^{ij} Cov_{μ}(F, Q_{ij}), where Q_{ij} is the integrated lattice stress (kernel B_{ij}(z)=(1/N^3)Σ_k e^{ikz}b_{ij}(k)); in particular d/dτ log Z = -∑ η^{ij}⟨Q_{ij}⟩.

### Corollary 1.3 — `1`

- **before:** Exact finite-lattice Euler/virial identities: ∑_i⟨Q_{ii}⟩ = (s-3/2)⟨S_{ε,M}⟩ + s(a ∂_a log Z + λ ∂_λ log Z), plus the rescaled partition-function ε-derivative identity at fixed N (with Jacobian term), valid for every mass counterterm including the nonconvex regime m^2-r<0.
- **after:** Exact finite-lattice Euler/virial identities: ∑_i⟨Q_{ii}⟩ = (s-3/2)⟨S_{ε,M}⟩ + s(a ∂_a log Z + λ ∂_λ log Z), plus the rescaled partition-function ε-derivative identity at fixed N (with Jacobian term), valid at fixed a=m^2-r (including the nonconvex regime a<0); for ε-dependent r an extra term +ε^{2s+1}(dr/dε)⟨Σψ²⟩ appears.

### Corollary 3.3 — `1`

- **before:** In d=3 the metric-variation trace is T^μ_μ = (s-3/2)S_kin - (3/2)V; for 0<s<1 its bilinear symbol s|p|^{2s} is non-polynomial and no local improvement cancels it, while at s=1 (massless) the standard improvement (δ_{μν}□ - ∂_μ∂_ν)φ^2/16 cancels the trace on shell.
- **after:** In d=3 the metric-variation trace is T^μ_μ = (s-3/2)S_kin - (3/2)V; for 0<s<1 its kinetic bilinear symbol (s-3/2)|p|^{2s}/2 is non-polynomial and no local improvement cancels it, while at s=1 (massless) the improvement (δ_{μν}□ - ∂_μ∂_ν)φ^2/16 (report normalization) cancels the trace on shell.

### Theorem 4.1 — `1`

- **before:** To first order in λ, c_λ(k) = c_ε(k) - 6λ C_ε(0) c_ε(k)^2 + O(λ^2); with the DGR mass counterterm r_{ε,M}=3λ C_ε(0)=(3λ/2)G_ε(0) the O(λ) correction cancels identically, c^ren_λ(k)=c_ε(k)+O(λ^2), and likewise for every metric deformation h.
- **after:** To first order in λ, c_λ(k) = c_ε(k) - 6λ C_ε(0) c_ε(k)^2 + O(λ^2), with c_λ(k):=ε^3Σ_z e^{-ikz}⟨φ_0φ_z⟩_λ; with the DGR mass counterterm r_{ε,M}=3λ C_ε(0)=(3λ/2)G_ε(0) the O(λ) correction cancels identically, c^ren_λ(k)=c_ε(k)+O(λ^2), and likewise for every metric deformation h.


---

## Second pair — B05 (idx 4) and B03 (idx 31)

After the second-pair proofcheck funnel (`smy5ku67y`), reported in `results/funnel_tier1/VERDICT.md`.
Patched statements (lengths ≤ 400; classes and counts unchanged: 1237 new / 328 ext / 120 cls / 3 unc).

## B05 (idx 4)

### Theorem 7 — `4`

- **before:** (i) For s=1 and every real smooth odd f, φ'=-f gives Q_{1,1,f}=e^(iφ)D e^(-iφ), so the odd deformation is a unitary gauge transformation. (ii) For f=a sin x and any s>0, E_1(a)=1+a^2(2^s-2)/(2(2^s-1))+O(a^4) for each eigenvalue bifurcating from the double eigenvalue 1 of H_s; the coefficient vanishes iff s=1, so for s≠1 the deformation is not isospectral to H_s and not unitarily equivalent to D_s.
- **after:** (i) For s=1 and smooth odd f, φ'=-f gives Q_{1,1,f}=e^(iφ)D e^(-iφ), so the odd deformation is a unitary gauge transformation. (ii) For f=a sin x and s>0, E_1(a)=1+a^2(2^s-2)/(2(2^s-1))+O(a^4) for each eigenvalue from the double eigenvalue 1 of H_s; the coefficient vanishes iff s=1, so for s≠1 and small a≠0 the deformation is not isospectral to H_s and not unitarily equivalent to D_s.

### Proposition 9 — `4`

- **before:** Let N be even and suppose Q is a self-adjoint operator on V_N with Q^2=(L_N)^s and RQR=-Q. No such Q exists with Q^2 equal to the full (L_N)^s (including the k=N/2 mode): the mode k=N/2 is R-fixed and has simple eigenvalue λ_{N/2}=4, so Q preserves its one-dimensional eigenspace and being odd under R forces Q=0 there, contradicting Q^2=4^s>0.
- **after:** Let N be even, s>0, and let Q be a self-adjoint operator on V_N with Q^2=(L_N)^s and RQR=-Q. No such Q exists: the mode k=N/2 is R-fixed and has simple eigenvalue λ_{N/2}=4, so Q preserves its one-dimensional eigenspace and being odd under R forces Q=0 there, contradicting Q^2=4^s>0.

### Proposition 12 — `4`

- **before:** Let m≥1 and H_m=|D|^(2m)=(-Δ)^m. A translation-invariant self-adjoint Fourier multiplier Q with Q^2=H_m and RQR=-Q has q(n)^2=|n|^(2m) and q(-n)=-q(n), forcing q(n)=sgn(n)|n|^m. This is a polynomial exactly when m is odd; for odd m, Q=D^m is local of order m, while for even m the unique choice Q=D_m=sgn(D)|D|^m is nonlocal, so H_m has no translation-invariant local odd square root.
- **after:** Let m≥1 and H_m=|D|^(2m)=(-Δ)^m. For a translation-invariant self-adjoint Fourier multiplier Q with Q^2=H_m and RQR=-Q, oddness gives q(n)=σ_n|n|^m (n≥1), q(-n)=-q(n) with arbitrary signs σ_n=±1. Q is local iff q is a polynomial, forcing q=±x^m: for odd m the local odd roots are ±D^m; for even m no translation-invariant local odd square root exists.

## B03 (idx 31)

### Theorem 6.1 — `31`

- **before:** The Mellin transform of F_{s,0} is 2Γ(z)π^(-z)ζ(2z-s), and contour shifting yields a full small-u expansion with leading term π^(-(s+1)/2)Γ((s+1)/2)u^(-(s+1)/2). Nonintegral rational twists have analogous zeta-coefficient expansions without the fractional-power leading term; at a=1/2 the leading large-t coefficient is 2(2π)^s(2^(1+s)-1)ζ(-s)t^(-1/2).
- **after:** The Mellin transform of F_{s,0} is 2Γ(z)π^(-z)ζ(2z-s); contour shifting yields a small-u expansion with leading term π^(-(s+1)/2)Γ((s+1)/2)u^(-(s+1)/2). Nonintegral rational twists have analogous zeta expansions (no fractional-power term); at a=1/2 the t^(-1/2) coefficient is 2(2π)^s(2^(1+s)-1)ζ(-s) for s∉2ℤ_{>0} (0 for s=2,4,..., exponential decay); a twist's t^(-1/2) term needs C_{r/N}(-s)≠0.


---

## Third pair — B08 (idx 15) and B03 (idx 30)

After the third-pair proofcheck funnel (`smy5vahgh`), reported in `results/funnel_tier1/VERDICT.md`.

`B08_items.tsv` idx 15: no statement change was needed (all nine statements are true; the flagged items were proof-level: Corollary 5.4(2)'s interval clause is proved by repair R1, Corollary 4.4 needs the strict $R=R_0$ line, and report line 199 is non-headline).

`B03_items.tsv` idx 30: one statement patched (Theorem 5.1, the Mellin-strip clause). Lengths stay within 400; classes and counts are unchanged.

### Theorem 5.1 — `30`

- **before:** For a primitive mth root ω and Re w>1, D(w,ω)=Σd(n)ω^n n^(−w)=m^(−2w)Σ(1≤a,b≤m)ω^(ab)ζ(w,a/m)ζ(w,b/m). Consequently the Mellin transform of F_s^(ω) is Γ(z)D(z+s,ω) where Re(z+s)>1.
- **after:** For a primitive mth root ω and Re w>1, D(w,ω)=Σd(n)ω^n n^(−w)=m^(−2w)Σ(1≤a,b≤m)ω^(ab)ζ(w,a/m)ζ(w,b/m). Consequently the Mellin transform of F_s^(ω) is Γ(z)D(z+s,ω) for Re z>max(0,1−Re s).

