#!/usr/bin/env python3
"""Validate and merge the B08 item-level TSVs of swarm smy5gu14p (+ gap-fill smy5gy72m)
into results/census/B08_items.tsv.

Sources (one per slice of results/census/B08_index.tsv):
  A idx 1-6   .ultramath/smy5gu14p/m2/b08_items.tsv   (accepted)
  B idx 7-12  .ultramath/smy5gu14p/m1/b08_items.tsv   (accepted)
  C idx 13-18 .ultramath/smy5gu14p/m3/b08_items.tsv   (validated on disk)
  D idx 19-24 .ultramath/smy5gu14p/m6/b08_items.tsv   (accepted)
  E idx 25-30 .ultramath/smy5gu14p/m5/b08_items.tsv   (accepted)
  F idx 31-37 .ultramath/smy5gy72m/m1/b08_items.tsv   (gap-fill)  or
              .ultramath/smy5gu14p/m3/b08_items_F.tsv
"""
import csv, json, os, sys

ROOT = "results/census"
HDR = ["idx","volume","swarm_dir","item_label","kind","title","statement","class"]

SLICES = [
    ("A", range(1, 7),   [".ultramath/smy5gu14p/m2/b08_items.tsv"]),
    ("B", range(7, 13),  [".ultramath/smy5gu14p/m1/b08_items.tsv"]),
    ("C", range(13, 19), [".ultramath/smy5gu14p/m3/b08_items.tsv"]),
    ("D", range(19, 25), [".ultramath/smy5gu14p/m6/b08_items.tsv"]),
    ("E", range(25, 31), [".ultramath/smy5gu14p/m5/b08_items.tsv"]),
    ("F", range(31, 38), [".ultramath/smy5gy72m/m1/b08_items.tsv", ".ultramath/smy5gu14p/m3/b08_items_F.tsv"]),
]

def read_tsv(path):
    lines = open(path, encoding="utf-8").read().split("\n")
    if lines and lines[-1] == "":
        lines = lines[:-1]
    if lines[0].split("\t") != HDR:
        raise SystemExit(f"{path}: bad header {lines[0]!r}")
    rows = []
    for i, ln in enumerate(lines[1:], 2):
        parts = ln.split("\t")
        if len(parts) != 8:
            raise SystemExit(f"{path}:{i}: {len(parts)} fields")
        rows.append(dict(zip(HDR, parts)))
    return rows

def main():
    idx_rows = {r["idx"]: r for r in csv.DictReader(open(f"{ROOT}/B08_index.tsv"), delimiter="\t", quoting=csv.QUOTE_NONE)}
    merged = []
    provenance = {}
    for name, rng, candidates in SLICES:
        # prefer an explicit slice-F file path order; pick first that exists and covers the range
        chosen = None
        for cand in candidates:
            if not os.path.exists(cand):
                continue
            rows = read_tsv(cand)
            idks = {r["idx"] for r in rows}
            if idks == {str(i) for i in rng}:
                chosen = (cand, rows); break
        if chosen is None:
            print(f"slice {name}: MISSING or incomplete (tried {candidates})")
            continue
        cand, rows = chosen
        provenance[name] = dict(path=cand, rows=len(rows))
        # validate
        errs = []
        for r in rows:
            k = r["idx"]
            x = idx_rows.get(k)
            if x is None:
                errs.append(f"{cand}: unknown idx {k}"); continue
            if r["volume"] != x["volume"] or r["swarm_dir"] != x["swarm_dir"]:
                errs.append(f"{cand}: meta mismatch idx {k}")
            if r["class"] not in ("new","ext","cls","unc"):
                errs.append(f"{cand}: class {r['class']!r} idx {k}")
            if r["kind"] not in ("Theorem","Proposition","Corollary","Result"):
                errs.append(f"{cand}: kind {r['kind']!r} idx {k}")
            if len(r["statement"]) > 400: errs.append(f"{cand}: statement >400 idx {k}")
            if len(r["title"]) > 80: errs.append(f"{cand}: title >80 idx {k}")
            if not r["statement"].strip() or not r["title"].strip(): errs.append(f"{cand}: empty text idx {k}")
        import collections
        c = collections.defaultdict(collections.Counter)
        for r in rows: c[r["idx"]][r["class"]] += 1
        for i in rng:
            x = idx_rows[str(i)]
            exp = (int(x["n_items"]), int(x["n_new"]), int(x["n_ext"]), int(x["n_cls"]), int(x["n_unc"]))
            cnt = c.get(str(i), collections.Counter())
            got = (sum(cnt.values()), cnt.get("new",0), cnt.get("ext",0), cnt.get("cls",0), cnt.get("unc",0))
            if got != exp:
                errs.append(f"{cand}: count mismatch idx {i}: got {got} exp {exp}")
        if errs:
            print(f"slice {name}: {len(errs)} ERRORS"); [print("  ", e) for e in errs[:20]]
            raise SystemExit(1)
        print(f"slice {name}: OK {len(rows)} rows from {cand}")
        merged += rows
    # order by idx then original order
    order = {r["idx"]: i for i, r in enumerate(merged)}  # stable within file order
    merged.sort(key=lambda r: (int(r["idx"]), order[r["idx"]]))
    print("merged rows:", len(merged))
    if len(merged) != 172:
        print("NOTE: not all 172 rows present yet (" + str(len(merged)) + ")")
    with open(f"{ROOT}/B08_items.tsv", "w", newline="", encoding="utf-8") as f:
        w = csv.writer(f, delimiter="\t", lineterminator="\n")
        w.writerow(HDR)
        for r in merged: w.writerow([r[h] for h in HDR])
    json.dump(provenance, open(".scratch/census_check/b08_provenance.json", "w"), indent=1)
    print("wrote", f"{ROOT}/B08_items.tsv")

if __name__ == "__main__":
    main()
