# Corpus census — screening sources for counting new theorems (27 Dec 2026)

`results/census/sources/` holds read-only byte-identical copies of the 434 `report.md`/`report.tex`
files of the **53 findings volumes** of the companion project (`p-46c6b8f0e0c343cdae67c8c4dd7fd61a`),
excluding nothing: all `swarm_*/report.*` under `results/*/` there (12.6 MB).

- `manifest.tsv` — one row per report: batch, volume, swarm_dir, file, title, chars, already_audited.
- `batches/B01.txt` … `B12.txt` — the 12 balanced batches (~30–40 reports, ~1.0–1.1 MB each).
- `already_audited=Y` marks the 15 reports that went through the two proofcheck funnels (funnel 1:
  RENYI 4, MONOTONE 1, LOEWNER 2, FUJITA 1, S2RES 1; funnel 2: KK1, KREIN3, KREIN8, RELMECH2,
  OVERLAP_KREIN1, OVERLAP_RELMECH8). Exclude them from the new count (their verdicts are in
  `results/funnel/VERDICT.md` and `results/funnel2/VERDICT.md`).

## Screening protocol

For each report, read the title, abstract/summary, and the headline Theorem/Proposition/Corollary
items (usually the report's first pages or its "Summary of results" section). No proofchecking.

Count per report:
- `n_items` — theorem-type headline items the report presents as its own results
  (Theorem/Proposition/Corollary statements; not Lemmas/Definitions/Remarks).
- `n_new` — those judged *candidate-new*: not classical textbook material, not quoted from the
  archive/other reports, not a named known theorem.
- `n_ext` — those that are extensions/sharpened versions of known or archived results.
- `n_cls` — those classical/archived/restatements, or (for audit reports) no new theorem claim.
- `n_unc` — items whose status cannot be decided from the text.
- `label` — one of: strong-new | modest-new | extension-only | classical-audit | mixed | cannot-tell.
- `headline` — one-line statement of the most significant claimed result (empty if audit/classical).

"New" here means *candidate-new from a reading of the report text and standard mathematical
knowledge*; it is not a literature-priority finding.
