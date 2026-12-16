Twisted-open: six audit-revision commits
========================================

Base commit: a6b276a (parent of d3786dd)
Range: d3786dd^..8ff8a68 (6 commits)

  1. d3786dd  Twisted-open: apply remaining audit fixes (Thm 6.3 normalisation, cosh remark, boundary windows, T>0, minor slips)
  2. 6c6753a  Twisted-open: repair Theorem 5.7(iv) proof via homoclinic points; separate moment-law wording in intro
  3. 5d1d256  Twisted-open: define Pell symbols in Rem 8.6 and apply safe audit minors
  4. 388d79a  Twisted-open: apply m6's remaining minor fixes (reduction proof, Icorr domain, citations, bounds)
  5. d9ce8f9  Twisted-open: add Cor 8.2 growth hypothesis and apply remaining audit minors
  6. 8ff8a68  Twisted-open: drop unused figure labels, add rapidity subtitle, remove redundant integrality hypotheses

Each 000N-*.patch is a git format-patch file including the PDF binary deltas.
To reproduce the six commits on top of a6b276a:

    git checkout -b twisted-open-revisions a6b276a
    git am 0001-*.patch 0002-*.patch 0003-*.patch 0004-*.patch 0005-*.patch 0006-*.patch

The last commit (8ff8a68) is the current HEAD; at that point the build is clean
(22 pages, 0 errors, 0 overfull boxes, no undefined references/citations).
