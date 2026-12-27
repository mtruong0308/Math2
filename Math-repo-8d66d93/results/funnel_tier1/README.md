# Tier-1 proofcheck funnel — packages B02-10 and B08-01 (27 Dec 2026)

Read-only copies of the first two tier-1 candidates of the item-level corpus census
(`results/census/STRONG_CANDIDATES.md`), for refereeing proofcheck.

| dir | census id | source (companion project `results/...`) | title |
|---|---|---|---|
| B02-10 | B02-10 | `padic_kk_findings/swarm_smxveokvc_m2` | Finite-level and profinite p-adic circles: spectra, heat traces, zeta functions, and Newton polygons |
| B08-01 | B08-01 | `fractional_open_qft_iii_findings/swarm_smy4re7kw_m1` | Lattice Ward identities and metric-strain response for the DGR fractional $\Phi^4_3$ measure |

Each dir holds `report.md`, the report's own verification script and its saved output
(byte-identical copies from the companion project, `cmp`-checked; the companion originals were not touched):

- `B02-10/`: `report.md` (67,831 B), `certify.py`, `certify_output.txt`
- `B08-01/`: `report.md` (36,642 B), `verify.py`, `verify_output.txt`

Headline items (all candidate-new in the census):

- B02-10 (13 items): Theorem 2.2 (integral representation by the ball Vladimirov operator), 3.1 (explicit heat kernel in terms of $v_p$), 3.3 (Mellin expansion, log-periodic heat asymptotics), 3.5 (sharp Weyl law), 4.1 (spectral zeta, pole lattice, determinant, Casimir energy), 4.3 (finite-level zeta: all zeros on the critical line), 4.5 (Green kernel), 6.1 (profinite limit of the cycle Ihara zeta), 6.2 (cycle Laplacian characteristic polynomial and Newton polygon), 6.3 (shifted Ihara numerator Newton polygon), 7.2 (first Newton slope), 7.4 (pole trichotomy), Result 1 (sharp p-adic obstructions).
- B08-01 (11 items): Theorem 1.1 (exact finite-volume strain Ward identity), Corollary 1.2 (exact trace identity), Corollary 1.3 (exact Euler/virial relations), Theorem 2.2 (exact infinite-lattice tail), Theorem 3.1 (free continuum limit of the strain response), Theorem 3.2 (no local quadratic stress tensor; metric-variation proof), Corollary 3.3 (trace obstruction and sharpness at $s=1$), Theorem 4.1 (exact first-order covariance and mass counterterm), Corollary 4.2, Proposition 4.3, Proposition 5.1.

Item statements: `results/census/B02_items.tsv` (idx 10) and `results/census/B08_items.tsv` (idx 1).

## Second pair (started 27 Dec 2026) — B05-04 and B03-31

| dir | census id | source (companion project `results/...`) | title |
|---|---|---|---|
| B05-04 | B05-04 | `fractional_qft_string_findings/swarm_smy45encj_m6` | Fractional supercharges on the circle: exact N=2 model, index rigidity, and no-go for fractional spin/statistics |
| B03-31 | B03-31 | `fractional_qseries_modular_findings/swarm_smy4v4gqj_m7` | Fractional Laplacian on the circle, Jacobi theta kernels, and fractional Lambert series |

- `B05-04/`: `report.md` (46,953 B), `verify.py`, `verification_output.txt`, `submission_draft.txt` — 15 headline items (11 candidate-new, 4 classical)
- `B03-31/`: `report.md` (23,567 B), `sources.md`, `verify.py`, `verify_output.txt` — 11 headline items (10 candidate-new, 1 extension)

## Third pair (started 27 Dec 2026) — B08-15 and B03-30

| dir | census id | source (companion project `results/...`) | title |
|---|---|---|---|
| B08-15 | B08-15 | `fractional_general_relativity_findings_v/swarm_smy57rzgn_m7` | Extended-source magnification of the $d$-dimensional fractional point lens: exact transport identity, exact ball formula, and the sharp order threshold $s=1$ |
| B03-30 | B03-30 | `fractional_qseries_modular_findings/swarm_smy4v4gqj_m6` | Fractional Weyl calculus on Lambert and Eisenstein series: Mellin–Barnes asymptotics, modular reciprocities, and root-of-unity boundary expansions |

- `B08-15/`: `report.md` (25,686 B), `sources.md`, `verify.py`, `verify_output.txt` — 9 headline items (all candidate-new)
- `B03-30/`: `report.md` (28,184 B), `sources.md`, `verify.py`, `verify_output.txt` — 12 headline items (9 candidate-new, 2 classical, 1 extension)

Item statements: `results/census/B08_items.tsv` (idx 15) and `results/census/B03_items.tsv` (idx 30).
