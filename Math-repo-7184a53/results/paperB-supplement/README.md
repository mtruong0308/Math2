# Supplementary material for Paper B

**Paper B:** *Splitting the Aut-lift for even lattices — discriminant kernels,
obstructions, and exact classifications* (`results/splitting-autlift.pdf`).

This directory collects the certificate scripts, their recorded outputs and the
explicit data files referred to in Appendix A of the paper.  The subdirectory
structure mirrors the working repository (`<swarm>/<member>/`, paths relative to
`.ultramath/` in the working repository); the paper's Appendix A names the scripts
by these relative paths.

All computations use exact integer/rational arithmetic in SageMath (Sage 10.x);
the `.out` files record the printed checks.  No file in this directory is needed to
read the paper: Appendix A states what each group of scripts certifies.

## Directory map

| Directory | Paper B statement |
|---|---|
| `smxqjlyks/m1/` | Theorem 7.1: exponent-2 forms with `|Aut| = 2` (`certify_d1.py`, `verify_n4.py`; 7168 forms on `(Z/2)^4`). |
| `smxqn0kls/m1/`, `smxqn0kls/m2/` | Theorem 7.2: definite `A_1^2^±` genera in ranks 2, 6, 10, 14 (two independent runs). |
| `smxqoiwhk/m2/`, `smxqoiwhk/m1/` | Theorem 7.3: definite `Δ_3^1, Δ_3^2` genera in ranks 7, 9, 15; independent confirmation and det ≤ 128 rank-15 search. |
| `smxqrbyrt/m1/`, `smxqpbpg7/m2/` | Theorem 7.4: rank-17 determinant-32 and det ≤ 128 searches, corrected order-4 bound. |
| `smxqyjrcp/m1/` | Theorem 7.5: rank-23 `Δ_3^2` full-root layer (92 classes, det R ≤ 512) and the 9 `E_8`-containing classes (`certify.py`, `certify.out`). |
| `smxqpbpg7/m1/` | Theorem 7.6: family in ranks `15 + 8j`; four further certified det-32 families (Appendix A.4). |
| `smxqpbpg7/m2/` | Theorem 7.7: three families in ranks `17 + 8j`; `E_8` propagation; rank-17 checks. |
| `smxprmwaq/m4/`, `smxq3s9eh/m8/` | Proposition 8.1 and §8: section/conjugacy counts and lower bounds. |
| `smxqfzc00/m3/` | §4 applications: `5U ⊕ U^2` profiles and sharpness examples. |
| `smxqhww5w/m4/` | Theorem 6.1: the non-split family `L_p = U ⊕ <16p>` and its reflection checks. |
| `smxr6igyz/m5/` | Theorem 6.2: stabilisation of `L_p = U ⊕ <16p>` (`certify_stabilization.py`). |
| `smxr6igyz/m6/` | Theorem 7.8: rank-18 surjective non-split class with `Q = C_2` (`certificate.py`, `search_rank18.py`). |
| `smxr6igyz/m7/` | §9: carry data versus the Aut-lift obstruction (`run_all.sh`, `certify_carry.py`, `verify_*.sage/.py`). |
| `smxr6igyz/m8/` | Theorem 7.9: the rank-18 `A_1^2+` genus (13 classes; `verify_all18.sage`, `certify_class12.sage`). |
| `smxr6igyz/m1/` | Theorem 7.11: index-4 sublattices of `E_8` (11 Weyl orbits, 10 isometry classes; `orbits.py`, `classes.py`, `autgroups.py`, `split.py`, `sections.py`, `isometry_pair.py`). |
| `smxr6igyz/m2/` | Theorems 5.4–5.5: the family `mU` and rank-2 indefinite surjective non-split lattices (`mU_check.py`, `verify_examples.py`, `certify_rank2.py 1000`, `enum_forms.py`, `rank2_aut.py`, `rank2_lib.py`). |
| `smxr6igyz/m4/` | Theorem 7.10: the rank-8 determinant-9 genus (4 classes; `work/certify_rank8_det9.sage`, `work/neighbors_p2_p5.sage`, `work/confirm_p5.sage`, `work/w6_hom.sage`, `work/wd7_classes.sage`). |

## Running the scripts

Every script cited in Appendix A of the paper runs from its own directory in this
copy: `cd <dir> && python3 <script>.py`, or `sage <script>.sage` for the SageMath
10.8 scripts.  `smxqn0kls/m2/neighbor_orbits.sage` takes one argument (`D10`,
`E8A1`, `D14`, `E8D6`, `E7sq` or `L4`); the outputs for `D10`, `D14`, `E8D6`,
`E7sq`, `L4` are combined in `neighbor_orbits.out`.  The `.out` files are the
recorded outputs; `smxqyjrcp/m1/analyze_m5678.out` is the complete 191-type run.

## Notes

* Scripts are archived as run in the working repository; a few auxiliary scripts
  contain absolute paths from that environment and would need path adjustments to be
  re-run from another directory.  The main certificate scripts are relative-path
  self-contained within their member directories.
* `.out` files are the printed certificates; `.json`, `.csv` and `.txt` files contain
  the explicit Gram matrices, glue subgroups, sections and tables cited in the paper.
* Member reports (`report.md`) are not included for the original members; the
  statements they support are reproduced in the paper and its Appendix A.  The
  `smxr6igyz/m4`, `m5`, `m6`, `m7` and `m8` directories include their `report.md`
  files; `smxr6igyz/m1` and `m2` ended without a report and are certified by
  their scripts and recorded outputs.
