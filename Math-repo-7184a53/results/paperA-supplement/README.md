# Supplementary material for Paper A

**Paper A:** *Signature modulo 8 and lattice realisations of finite metric groups —
permissible Hermitian and Krein spaces for anomaly data*
(`results/signature-mod8.pdf`).

This directory collects the certificate scripts, recorded outputs and explicit data
referred to in Appendix A of the paper.  The subdirectory structure mirrors the
working repository (`<swarm>/<member>/`, paths relative to `.ultramath/` in the
working repository); Appendix A lists the scripts by these relative paths.

All computations use exact integer, rational or cyclotomic arithmetic (Sage/Python);
`.out`/`.txt` files record the printed checks.  No file in this directory is needed
to read the paper: Appendix A states what each group of scripts certifies.

## Directory map

| Directory | Paper A statements / certificates |
|---|---|
| `smxplacod/m4/` | Block table (114 Gram matrices), 523-class census, orders ≤ 32, 64/81/128/256 and 49/121/125; scripts `compute_table32.py`, `verify_blocks.py`, `block_table.py`, `verify_criterion.py`, `verify_cond.py`, `verify_small_anti.py`, `summary_stats.py`. |
| `smxplacod/m3/` | Blockwise signs, relations and examples (`scripts/report_checks.py`). |
| `smxpui859/m1/` | Witt group, Adams twists and tensor products (`verify.py`, `certificates.txt`). |
| `smxpui859/m3/` | Higher Gauss sums (Q2) tables, obstructions and completeness census (`scripts/verify_q2_obstructions.py`, `scripts/verify_kk_small.py`). |
| `smxpui859/m7/` | Q5 anti-isometry extension: small certificates, order-128 search, Lagrangian minimum 16 (`q5_cert_small.py`, `q5_search128.py`, `q5_lagr_min.py`). |
| `smxpsqsdi/m1/`, `m6/`, `m3/` | Q3 2-adic Hermitian/Brown lift: trace blocks, small cases, Z/4 and odd-prime checks (`scripts/verify_blocks.py`, `verify_q3.py`, `verify_claims.py`). |
| `smxpx42rt/m3/` | `s_min` census, carry cocycle, low-rank validation (`scripts/smin_certificate.py`, `scripts/cocycle_certificate.py`, `scripts/validate_lowrank.py`). |
| `smxq24e5t/m1/`, `m7/` | τ census: 523 classes, order 256, extended orders (`census.py`, `census_256.py`). |

## Running the scripts

Run each script from its own directory (`cd <dir> && python3 <script>.py`).  Two
path conventions apply:

* the three Q5 scripts in `smxpui859/m7/` put `../../../.ultramath/smxplacod/m4`
  on `sys.path`; copy the directory to a parent as `.ultramath/` first, e.g.
  `mkdir -p /tmp/pa && cp -r paperA-supplement /tmp/pa/.ultramath`, then run
  from `/tmp/pa/.ultramath/smxpui859/m7` (or run them in the working repository);
* the scripts `smin_certificate.py`, `cocycle_certificate.py` and
  `validate_lowrank.py` under `smxpx42rt/m3/scripts/` import from `scripts/` and
  write into `work/`, so they are run from `smxpx42rt/m3/` as
  `python3 scripts/<name>.py`.

`smxq24e5t/m7/reproduce.sh` reruns the certificates of that directory in about four
minutes.  `smxq24e5t/m7/census_extended.py` (the extended-order census, 1285
classes) reads an absolute path to `smxpx42rt/m6/tables/classes.csv` of the working
repository and is kept as archived.

## Notes

* Scripts are archived as run in the working repository; some auxiliary files keep
  absolute paths from that environment, while the main certificate scripts use
  member-relative paths.
* Member reports (`report.md`) and reference PDFs are not included; the statements
  they support are reproduced in the paper and its Appendix A.
