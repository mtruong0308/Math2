# Sources and provenance for member `m7` (swarm `smy57rzgn`)

This file separates classical/archived inputs from the new results proved in `.ultramath/smy57rzgn/m7/report.md`. No literature-priority claim is made.

---

## A. Archived and accepted prior results used as input (not re-proved as new)

1. **Accepted report `results/fractional_general_relativity_findings_iii/swarm_smy55p1ko_m5/report.md`** (member `m5`, swarm `smy55p1ko`; cited as [iii/m5]).
   This is the direct input for the present report. We use, without re-proving:
   - Lemma 1–2 and Theorem 3: the \(d\)-dimensional Riesz fundamental kernel, the sharp point-source order barrier \(0<s<d\) with logarithmic endpoint \(s=d\), and the exact deflection coefficient \(K_{d,s}\);
   - Proposition 4: the exact \(d\)-dimensional fractional point lens, the Einstein hypersphere radius \(\theta_E=(K_{d,s}m)^{1/(d+2-s)}\), and the two image equations \(y-y^{-p}=u\) and \(x^{-p}-x=u\) with \(p=d+1-s\);
   - Proposition 5: the exact radial/tangential Jacobian eigenvalues and unsigned magnifications
     \[
     \mu_+=\frac{1}{(1+p y^{-q})(1-y^{-q})^{d-1}},\qquad
     |\mu_-|=\frac{1}{(1+p x^{-q})(x^{-q}-1)^{d-1}},
     \]
     and the near-caustic law \(\mu_{\mathrm{tot}}(u)\sim 2(p+1)^{-1}u^{-(d-1)}\);
   - Theorem 7 and Corollary 8: the far-point-source sign classification (demagnification precisely for \(1\le s<2\), amplification for \(0<s<1\) and \(s\ge2\), with the \(d=2\), \(s=2\) endpoint special);
   - §6 scope items 3–4 ("Asymptotic magnification only"; "Point sources only"), which state the open extended-source/finite-radius questions addressed here.

2. **Accepted report `results/fractional_general_relativity_findings_iv/swarm_smy567602_m7/report.md`** (member `m7`, swarm `smy567602`).
   Used only for scope and context: it proves global existence and properness of the multi-plane fractional point-lens Fermat functional, and explicitly lists caustic topology, image counts, magnification sums, and extended/non-singular sources as not analyzed. The present report settles one narrow single-plane centered-source subcase; it does not re-use its multi-plane theorems.

3. **Accepted report `results/fractional_general_relativity_findings_ii/swarm_smy54b9w9_m8/report.md`** (member `m8`, swarm `smy54b9w9`).
   Context only: finite-offset demagnification of the \(2\)-dimensional fractional point lens for point sources and \(0<s\le1\). No theorem from it is used as a proof input here.

4. **Volume I, `results/fractional_general_relativity_findings.tex` / `_humanized.tex`**, Part III (*Fractional thin-lens gravity*) and its Open points.
   It records the original 2D reduced thin-lens model, the Riesz-kernel order barrier, the point-lens formulas, and the open points on multi-plane lenses, non-axisymmetric caustics, and regular/extended profiles. The present report stays in that reduced static thin-lens arena.

5. **Archived report `.ultramath/smy3iinmw/m1/report.md`** (swarm `smy3iinmw`, member `m1`).
   Original 2D fractional thin-lens report; its \(d=2\) formulas are the specialization of [iii/m5] used here only as background/consistency checks. Not re-proved.

---

## B. Classical background (standard, not claimed new)

- Standard thin-lens lens equation \(\beta=\theta-\alpha(\theta)\), Jacobian magnification \(|\det(I-D\alpha)|^{-1}\), and flux conservation for extended sources. These are the standard definitions fixed in the archived Part III model and in [iii/m5].
- Elementary real analysis: monotone implicit functions, change of variables, Taylor expansion, and the mean value theorem.
- The \(d=2\), \(s=2\) specialization (3.7), \(\mathcal M=\sqrt{1+4/R^2}\), is the elementary uniform-disk average of the standard GR point-lens magnification; it is derived algebraically in the report from (3.2) and is included only as a consistency check, not as a priority claim.

No external research literature was needed as a theorem input; no literature-priority audit was performed.

---

## C. New results proved in `.ultramath/smy57rzgn/m7/report.md`

1. **Theorem 2.1 (Exact transport identity).** For every radial surface-brightness profile \(I\), the total unsigned magnification integral over the source plane equals the one-dimensional image-plane integral
   \[
   \int_0^\infty I(u)\mu_{\mathrm{tot}}(u)u^{d-1}du
   =\int_1^\infty I(y-y^{-p})y^{d-1}dy+\int_0^1 I(x^{-p}-x)x^{d-1}dx,
   \]
   with the Jacobian factors cancelling exactly.

2. **Theorem 3.1 and Corollary 3.2 (Exact centered-ball and annulus formulas).**
   For the centered uniform ball of radius \(R\),
   \[
   \mathcal M_{d,s}(R)=\frac{Y(R)^d-X(R)^d}{R^d},
   \]
   where \(Y-Y^{-p}=R\), \(X^{-p}-X=R\); and the corresponding annulus formula (3.3).

3. **Theorem 4.1 (Small-radius expansion).**
   \[
   \mathcal M_{d,s}(R)=\frac{2d}{p+1}R^{-(d-1)}
   \left[1+\frac{(d+p-2)(d+2p-1)}{6(p+1)^2}R^2+O(R^4)\right].
   \]

4. **Lemma 4.2, Theorem 4.3 and Corollary 4.4 (Large-radius master expansion and explicit demagnification threshold).**
   \[
   \mathcal M_{d,s}(R)=1+dR^{-(p+1)}-R^{-d(1+1/p)}+O(R^{-2p-2})+O(R^{-d(1+1/p)-1}),
   \]
   with the three regimes \(0<s<1\), \(s=1\), \(1<s\le d\), and the explicit \(R_0\) in (4.7) such that \(\mathcal M_{d,s}(R)<1\) for all \(R\ge R_0\) when \(0<s<1\).

5. **Lemma 5.1, Proposition 5.2 and Theorem 5.3 (Global sign theorem at the sharp threshold \(s=1\)).**
   - Order monotonicity \(\partial_p(Y^d-X^d)<0\);
   - exact derivative sign analysis at \(p=d\) via \(\phi(t)=t^d/(t^{d+1}+d)\) proving strict decay and \(\mathcal M_{d,1}(R)>1\) for all \(R>0\);
   - consequently \(\mathcal M_{d,s}(R)>1\) for all \(R>0\) whenever \(s\ge1\) (including the endpoint \(s=d\)).

6. **Corollary 5.4 and Remark 5.5.** For \(0<s<1\), existence of a crossing \(\mathcal M_{d,s}(R_c)=1\), a nonempty open demagnification interval extending to infinity, and a global minimum strictly below \(1\); and the contrast with the archived far-point-source sign.

7. **Deterministic verification.** `verify.py` and saved output `verify_output.txt` (ending in `ALL CHECKS PASSED`), including symbolic identities, high-precision root solves, asymptotic coefficients, global sign checks, the explicit \(R_0\) inequality, and an independent Gauss–Legendre quadrature check of the annulus formula.

No archived or accepted result is re-proved as new; all items in this section are proved in the report.
