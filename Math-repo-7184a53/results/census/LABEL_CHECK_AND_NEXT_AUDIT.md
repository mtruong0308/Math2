# Flagged-label check, and next priority-audit shortlist (27 Dec 2026)

Check of the 21 judgment calls listed in `NEW_SCREEN.md` §Labels to check, then a recommended
subset of the strong-new items for the next priority audit.

## 1. Flagged labels — check against the source text

All 21 flags were re-read against `results/census/sources_new/<volume>/<swarm_dir>/report.md`.
**Every flagged label stands; no count or class in `NEW_items.tsv` / `NEW_index.tsv` changes**
(totals stay 171 items: 140 new, 19 ext, 12 cls, 0 unc; labels 21 strong-new, 7 modest-new,
11 mixed, 1 extension-only).

| idx | flag | source evidence checked | outcome |
|---:|---|---|---|
| 3 | Theorem 1(a) called classical | §5: "The explicit Padé formula for $(1+z)^\alpha$ is classical; the residue-sign/index computation for the rational approximants is proved here" | stands (the index computation is the counted new content) |
| 5 | mixed (1 new, 3 ext, 1 cls) | §3: "The separable-symbol formula (1.19) and the product family (1.14)–(1.16) are new"; §1 says the $D\ge2$ theorem extends the archived 2D one | stands; the product family (Theorem 2) is the one call a different reader could move to `new` |
| 7 | extension-only (2 ext, 0 new) | Status: "covering the whole range $\alpha>2$ left open in the archived Krein I m3 report (and recovering its table for $0<\alpha\le2$ as a consistency case)" | stands as `ext`; if completing an archived range is counted `new`, the report becomes 2 new / strong-new. Only label that flips on one call |
| 9 | Corollary 2.1 cls | "the archived theorem is a special case, not a new claim here" | stands |
| 10 | 1D/massive substatements arguably ext | report's new-content list (box threshold, transverse blocks) is followed | stands |
| 12 | label anomaly ("Theorems 1–3") | actual labels are Theorem 1.1, 1.3, 1.4, Corollary 1.5; no Theorem 1.2 | confirmed |
| 14 | modest-new | "$N=2$ specialization ... is included only as a consistency check and is not claimed as new" | stands |
| 18 | Proposition 4, Corollary 5 cls | §5: Green kernel is classical Bucur; report "does prove ... the asymptotics (1.16)–(1.18), and the scaling/limits" | `cls` defensible (short consequences of the classical formula); `ext` would also be arguable |
| 20 | Proposition 6 ext | "This proposition only records the exact remainder of the archived hoop inequality; the inequality itself is archived input." | stands |
| 23 | Proposition 2 cls | Proposition 2 is the purely-electric invariant identity (2.9)–(2.13), a standard reduction | stands |
| 25 | four cls; Theorem 4.1 kept new | §4: "the expanded ADM-mass/length formulas (3.6), (4.12) are classical"; §7 lists the Parseval representation and bound as new | stands |
| 26 | Theorems 1, 4 ext | Harrison transform (classical origin) and the named Majumdar–Papapetrou limit | stands |
| 27 | Theorems 2a/2b, 3a/3b counted separately | body prints Theorem 2a, 2b, 3a, 3b | stands (8 items) |
| 30 | Proposition 1, unnumbered Corollary cls | Proposition 1 = standard electrovacuum identity; Corollary restates archived (1.7)–(1.8); body numbering skips 7 | stands |
| 32 | Corollary 6 ext | "(3.15) recovers the archived value $12\pi^4$ of (1.8) and extends it to a universal off-axis profile" | stands |
| 33 | Corollary 2.2, Theorem 4.1, Theorem 6.1 ext | proofs: "follow immediately from ... m3 Theorem 4.1 after the substitution"; "insert ... archived seed asymptotics m3 (6.1)–(6.2)" | stands |
| 35 | four of five items ext | only Theorem 3 (Majumdar–Papapetrou photon rings) is new; Theorems 1–2, Propositions 1–2 extend the neutral light-ring classification | stands |
| 36 | Theorem 2.1 counted new | Remark 1.1 "we recover the area formula ... and do not claim it as new", but the ledger marks "charged horizon metric scaling ... new here (P)" | stands (the metric, not the area formula, is the new content) |
| 38 | Theorems 1, 3 counted new | ledger marks Theorems 1–7 "new here (P)" | stands |
| 39 | Corollary 6 counted new | "which is exactly the archived axis expansion (1.10)"; report tags it (N,V) | stands with flag; `cls`/`ext` also defensible |
| 40 | Corollary 2 cls; Propositions 1–2 new | Corollary 2: "(1.6) is archived and is not re-derived here"; Propositions 1–2 are presented as the report's own | stands |

Residual judgment calls a stricter reader could move (none changes the strong-new set):
**idx 7** (`extension-only` → possibly 2 new / strong-new), **idx 5 Theorem 2** (ext → possibly
new), **idx 18 Proposition 4 / Corollary 5** (cls → possibly ext), **idx 39 Corollary 6**
(new → possibly cls/ext).

## 2. Which strong-new items should get a priority audit next

The screen gives **21 strong-new reports carrying 81 candidate-new items** (140 new items in
all 40 reports). The first priority audit (`PRIORITY_AUDIT.md`) resolved 30 of 31 items as
PRIOR / KNOWN VARIANT / ELEMENTARY, so the next audit should spend its searches on the most
distinctive, non-elementary claims with clean searchable keywords.

### Recommended first batch — 12 reports, 26 items

**Exact two-rod Weyl / black-hole program (Merger I–III)**

1. **idx 27** (light rings, two-rod Weyl) — the whole headline package is distinctive:
   Theorem 1 (light rings in a static Weyl vacuum), Theorem 2a (equatorial light rings),
   **Theorem 2b (unfolding at the critical separation; golden-ratio $d_c=(\sqrt5-1)m$)**,
   Theorem 3a and 3b (outer/inner light ring near merger). 5 items.
2. **idx 28** (Misner equal-mass throat geometry) — Theorem 2.1 (exact throat area),
   **Theorem 2.2 (sharp area–mass inequality $A_{\rm th}>4\pi M_{\rm ADM}^2$)**, Theorem 3.1
   ($q$-series), Theorem 4.1 (near-contact asymptotic). 4 items.
3. **idx 36** (charged Harrison horizon geometry) — **Theorem 5.1 (exact Willmore functional,
   curvature variance, sharp inequality)**, Theorem 4.1 (global and cap Gauss–Bonnet
   identities). 2 items.
4. **idx 38** (null extrinsic geometry of the bifurcation horizons) — Theorem 1 (surface
   gravity of the neutral two-rod horizons), **Theorem 2 (second-order smooth Kruskal
   metric)**. 2 items.
5. **idx 30** (charged Petrov type) — Theorem 6 (equatorial Petrov classification) and
   Theorem 9 (Petrov type and unique ring in the MP limit). 2 items.
6. **idx 40** (distributional curvature and strut stress) — Theorem 1 (distributional
   Riemann/Ricci/Einstein and Israel tensors) and Theorem 2 (Killing energy, proper rest
   energy, Komar charge). 2 items.

**Krein-space / fractional covariance reports (Krein III–V)**

7. **idx 2** (reflection positivity on the interval) — Theorem 1: sharp threshold $0<p\le1$
   for the spectral fractional Dirichlet covariance, with explicit negative witnesses. 1 item.
8. **idx 4** (reflected Dirichlet covariance negative index) — Theorem 1: negative index
   infinite exactly on the odd-floor non-integer intervals, finite otherwise. 1 item.
9. **idx 17** (restricted fractional Dirichlet Laplacian) — Theorem 1 (reflection positivity
   for every $0<s\le1$ with the exact rank-one expansion) and Theorem 2 (sharp failure of the
   Boggio kernel family for $s>1$). 2 items.
10. **idx 1** (Caputo work form) — Theorem 1: complete Pontryagin-index classification for
    every $\beta>0$, settling the archived open range $(3,5)$. 1 item.
11. **idx 15** (Caputo–Fabrizio work form) — Theorem B (Pontryagin index one) and
    Theorem C (sharp boundary-defect threshold $\lambda_c(\beta,T)$). 2 items.
12. **idx 11** (fractional graph Laplacians) — Theorem 1 (positivity threshold $0<s\le1$
    with the non-complete-graph obstruction) and Theorem 2 (finite-torus classification and
    distance-two witnesses). 2 items.

### Second wave — if the first batch leaves capacity

- **idx 29** Theorems 1–3 (equatorial timelike geodesics and ISCO-type transitions), **idx 31**
  Theorems 1 and 4 (coaxial embedding threshold; horizon tidal tensor), **idx 37** Theorem 3
  and Proposition 7 (nonpositive optical scalar curvature; MP flatness), **idx 13** Theorems
  B–C (Navier biharmonic $2\times2$ Weyl matrix, index 2), **idx 19** Theorem 1
  ($z^\alpha\log z$ Pick kernels), **idx 12** Theorems 1.1 and 1.4, **idx 3** Theorem 1
  (diagonal Padé inertia), **idx 10** Theorem 1 (box reflection positivity).

### Hold — not worth a priority search yet

The seven `modest-new` reports (idx 6, 14, 16, 21, 22, 24, 39), the `extension-only` idx 7,
and the `mixed` reports whose new items are few relative to ext/cls (idx 5, 9, 18, 20, 23,
25, 26, 32, 33, 34, 35): each is either a small extension of archived results or carries
only a modest new core. Revisit only if the first two tiers leave capacity or a listed item
is settled.
