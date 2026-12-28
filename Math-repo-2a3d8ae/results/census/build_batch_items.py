#!/usr/bin/env python3
"""Merge accepted item-level slice TSVs into results/census/<Bxx>_items.tsv.

For each batch the SLICES list gives, in idx order, the source slice file per
slice object: (first_idx, last_idx, path).  Only batches whose slices are all
available are written.  Each slice is validated against <Bxx>_index.tsv.
"""
import csv, os, sys, collections, json

ROOT = "results/census"
HDR = ["idx","volume","swarm_dir","item_label","kind","title","statement","class"]

def S(sw, mem, batch):
    return f".ultramath/{sw}/{mem}/b{batch[1:].lower()}_items.tsv"

BATCHES = {
 "B01": dict(sw="smy5hcs7p", slices=[("m","m1"),("m","m2"),("m","m3"),("m","m4"),("m","m5")]),
 "B02": dict(sw="smy5hcscw", slices=[("m","m1"),("m","m2"),("m","m3"),("m","m4"),("m","m5"),("m","m6")]),
 "B03": dict(sw="smy5hd70a", slices=[("m","m1"),("m","m2"),("m","m3"),("m","m4"),("m","m5"),("m","m6"),("m","m7")]),
 "B04": dict(sw="smy5hd76m", slices=[("m","m1"),("m","m2"),("m","m3"),("m","m4"),("m","m5"),("m","m6"),("m","m7")]),
 "B05": dict(sw="smy5hd7dj", slices=[("m","m1"),("m","m2"),("m","m3"),("m","m4"),("m","m5")]),
 "B06": dict(sw="smy5hdo3n", slices=[("m","m1"),("m","m2"),("m","m4"),("hang","smy5hmz75/m1"),("m","m5"),("m","m6")]),
 "B07": dict(sw="smy5hdoa4", slices=[("m","m1"),("m","m2"),("m","m3"),("m","m4"),("m","m5"),("m","m6"),("m","m7")]),
 "B09": dict(sw="smy5hdogq", slices=[("m","m1"),("m","m2"),("m","m3"),("m","m4"),("m","m5"),("m","m6"),("m","m7")]),
 "B10": dict(sw="smy5he2qi", slices=[("m","m1"),("m","m2"),("m","m3"),("m","m4"),("m","m5"),("m","m6")]),
 "B11": dict(sw="smy5he2w5", slices=[("m","m1"),("m","m2"),("m","m3"),("m","m4"),("m","m5"),("m","m6"),("m","m7")]),
 "B12": dict(sw="smy5he325", slices=[("m","m1"),("m","m7"),("m","m6"),("m","m4"),("m","m3"),("hang","smy5hkujd/m2"),("hang","smy5hkujd/m3")]),
}

def slice_path(batch, tag, val):
    if tag == "m":
        return S(BATCHES[batch]["sw"], val, batch)
    return S("smy5hkujd" if "hkujd" in val else "smy5hmz75", val.split("/")[1], batch)

def read_items(path):
    lines = open(path, encoding="utf-8").read().split("\n")
    if lines and lines[-1] == "": lines = lines[:-1]
    if lines[0].split("\t") != HDR: raise ValueError(f"{path}: header mismatch")
    rows = []
    for i, ln in enumerate(lines[1:], 2):
        parts = ln.split("\t")
        if len(parts) != 8: raise ValueError(f"{path}:{i}: {len(parts)} fields")
        rows.append(dict(zip(HDR, parts)))
    return rows

def merge_batch(batch, write=True):
    idx_rows = list(csv.DictReader(open(f"{ROOT}/{batch}_index.tsv"), delimiter="\t", quoting=csv.QUOTE_NONE))
    idx_info = {r["idx"]: r for r in idx_rows}
    rows = []
    missing = []
    for tag, val in BATCHES[batch]["slices"]:
        p = slice_path(batch, tag, val)
        if not os.path.exists(p): missing.append(p); continue
        rows += read_items(p)
    # validate the whole batch
    errs = []
    c = collections.defaultdict(collections.Counter)
    for r in rows:
        x = idx_info.get(r["idx"])
        if x is None: errs.append(f"unknown idx {r['idx']}"); continue
        if r["volume"] != x["volume"] or r["swarm_dir"] != x["swarm_dir"]: errs.append(f"meta idx {r['idx']}")
        if r["class"] not in ("new","ext","cls","unc"): errs.append(f"class idx {r['idx']}")
        c[r["idx"]][r["class"]] += 1
    for k, x in idx_info.items():
        exp = (int(x["n_items"]), int(x["n_new"]), int(x["n_ext"]), int(x["n_cls"]), int(x["n_unc"]))
        got_c = c.get(k, collections.Counter())
        got = (sum(got_c.values()), got_c.get("new",0), got_c.get("ext",0), got_c.get("cls",0), got_c.get("unc",0))
        if got != exp: errs.append(f"idx {k}: got {got} exp {exp}")
    # order by idx then keep file order
    order = list(range(len(rows)))
    rows_sorted = [rows[i] for i in sorted(order, key=lambda i: (int(rows[i]["idx"]), i))]
    status = "OK" if (not missing and not errs) else "INCOMPLETE"
    if write and status == "OK":
        with open(f"{ROOT}/{batch}_items.tsv", "w", newline="", encoding="utf-8") as f:
            w = csv.writer(f, delimiter="\t", lineterminator="\n")
            w.writerow(HDR)
            for r in rows_sorted: w.writerow([r[h] for h in HDR])
    return status, len(rows), missing, errs

if __name__ == "__main__":
    for b in sorted(BATCHES):
        st, n, miss, errs = merge_batch(b)
        print(b, st, "rows", n, ("missing " + str(miss)) if miss else "", ("errs %d %s" % (len(errs), errs[:3])) if errs else "")
