#!/usr/bin/env python3
"""Build results/census/census_all.tsv and summary tables from accepted batch TSVs.

Reads:
  results/census/manifest.tsv
  results/census/batches/B*.txt  (via manifest batch assignment)
  the accepted per-batch census.tsv files under .ultramath/<swarm>/<member>/

Writes:
  results/census/census_all.tsv      concatenation of the primary TSV per batch (manifest order)
  results/census/batch_sources.tsv   provenance table: batch, reports, swarm, member, model, path
Prints markdown tables used in CENSUS.md.
"""
import csv, sys, collections, os

ROOT = "results/census"
HDR = ["batch","volume","swarm_dir","n_items","n_new","n_ext","n_cls","n_unc","label","headline","notes"]
LABELS = ["strong-new","modest-new","extension-only","classical-audit","mixed","cannot-tell","audited-funnel"]

# Primary accepted TSV per batch (+ duplicate screens for the rater-spread section).
SOURCES = {
 "B01": dict(primary=(".ultramath/smy5flko2/m12/census.tsv","smy5flko2","m12","mistralai/mistral-5-flash"),
             dups=[(".ultramath/smy5flko2/m2/census.tsv","smy5flko2","m2","deepseek/deepseek-v4.1-flash")]),
 "B02": dict(primary=(".ultramath/smy5flko2/m9/census.tsv","smy5flko2","m9","moonshotai/kimi-k3.1-pro"), dups=[]),
 "B03": dict(primary=(".ultramath/smy5flko2/m6/census.tsv","smy5flko2","m6","deepseek/deepseek-v4.1-flash"), dups=[]),
 "B04": dict(primary=(".ultramath/smy5flko2/m1/census.tsv","smy5flko2","m1","deepseek/deepseek-v4.1-flash"),
             dups=[(".ultramath/smy5flko2/m8/census.tsv","smy5flko2","m8","moonshotai/kimi-k3.1-pro")]),
 "B05": dict(primary=(".ultramath/smy5flko2/m4/census.tsv","smy5flko2","m4","deepseek/deepseek-v4.1-flash"), dups=[]),
 "B06": dict(primary=(".ultramath/smy5flko2/m7/census.tsv","smy5flko2","m7","moonshotai/kimi-k3.1-pro"), dups=[]),
 "B07": dict(primary=(".ultramath/smy5flko2/m3/census.tsv","smy5flko2","m3","deepseek/deepseek-v4.1-flash"), dups=[]),
 "B08": dict(primary=(".ultramath/smy5ft49z/m1/census.tsv","smy5ft49z","m1","deepseek/deepseek-v4.1-flash"), dups=[]),
 "B09": dict(primary=(".ultramath/smy5ft49z/m2/census.tsv","smy5ft49z","m2","deepseek/deepseek-v4.1-flash"),
             dups=[(".ultramath/smy5ft49z/m3/census.tsv","smy5ft49z","m3","moonshotai/kimi-k3.1-pro")]),
 "B10": dict(primary=(".ultramath/smy5fuc6z/m2/census.tsv","smy5fuc6z","m2","mistralai/mistral-5-flash"),
             dups=[(".ultramath/smy5fuc6z/m1/census.tsv","smy5fuc6z","m1","deepseek/deepseek-v4.1-flash")]),
 "B11": dict(primary=(".ultramath/smy5fv0pg/m1/census.tsv","smy5fv0pg","m1","deepseek/deepseek-v4.1-flash"),
             dups=[(".ultramath/smy5fuc6z/m1/census_B11.tsv","smy5fuc6z","m1","deepseek/deepseek-v4.1-flash")]),
 "B12": dict(primary=(".ultramath/smy5flko2/m5/census.tsv","smy5flko2","m5","deepseek/deepseek-v4.1-flash"), dups=[]),
}

def load_manifest():
    rows = list(csv.DictReader(open(f"{ROOT}/manifest.tsv", newline="", encoding="utf-8"), delimiter="\t"))
    return rows

def read_tsv(path):
    out = []
    with open(path, newline="", encoding="utf-8") as f:
        rd = csv.reader(f, delimiter="\t")
        hdr = next(rd)
        if hdr != HDR:
            raise SystemExit(f"bad header in {path}: {hdr!r}")
        for parts in rd:
            if not parts:
                continue
            if len(parts) != len(HDR):
                raise SystemExit(f"bad row width in {path}: {len(parts)}")
            out.append(dict(zip(HDR, parts)))
    return out

def validate(rows, batch, man_by_key):
    errs = []
    keys = {(r["volume"], r["swarm_dir"]) for r in rows}
    exp = {k for k, m in man_by_key.items() if m["batch"] == batch}
    if len(rows) != len(exp):
        errs.append(f"{batch}: {len(rows)} rows != {len(exp)} manifest rows")
    if keys != exp:
        errs.append(f"{batch}: key set differs: missing {len(exp-keys)}, extra {len(keys-exp)}")
    for i, r in enumerate(rows, 2):
        k = (r["volume"], r["swarm_dir"])
        if r["batch"] != batch:
            errs.append(f"{batch}:{i} batch field {r['batch']}")
        c = {f: int(r[f]) for f in ["n_items","n_new","n_ext","n_cls","n_unc"]}
        if any(v < 0 for v in c.values()):
            errs.append(f"{batch}:{i} negative count")
        if c["n_items"] < c["n_new"]+c["n_ext"]+c["n_cls"]+c["n_unc"]:
            errs.append(f"{batch}:{i} n_items < sum")
        aud = man_by_key[k]["already_audited"] == "Y"
        if aud:
            if r["label"] != "audited-funnel" or any(c.values()):
                errs.append(f"{batch}:{i} audited row not zeroed")
        elif r["label"] not in LABELS[:-1]:
            errs.append(f"{batch}:{i} bad label {r['label']!r}")
        if len(r["headline"]) > 150 or "\n" in r["headline"] or "\r" in r["headline"]:
            errs.append(f"{batch}:{i} headline length/char")
    return errs

def totals(rows):
    t = {f: sum(int(r[f]) for r in rows) for f in ["n_items","n_new","n_ext","n_cls","n_unc"]}
    lab = collections.Counter(r["label"] for r in rows)
    aud = sum(1 for r in rows if r["label"] == "audited-funnel")
    return t, lab, aud

def main():
    man = load_manifest()
    man_by_key = {(m["volume"], m["swarm_dir"]): m for m in man}
    by_batch_manifest = collections.defaultdict(list)
    for m in man:
        by_batch_manifest[m["batch"]].append(m)
    all_rows = []
    prov = []
    problems = []
    for b in sorted(SOURCES):
        src, sw, mem, model = SOURCES[b]["primary"]
        if not os.path.exists(src):
            problems.append(f"{b}: missing primary {src}")
            continue
        rows = read_tsv(src)
        errs = validate(rows, b, man_by_key)
        if errs:
            problems += [f"PRIMARY {e}" for e in errs]
        # order rows in manifest order for the batch
        order = {(m["volume"], m["swarm_dir"]): i for i, m in enumerate(by_batch_manifest[b])}
        rows.sort(key=lambda r: order.get((r["volume"], r["swarm_dir"]), 10**6))
        all_rows += rows
        t, lab, aud = totals(rows)
        prov.append(dict(batch=b, reports=len(rows), screened=len(rows)-aud, audited=aud,
                         swarm=sw, member=mem, model=model, path=src,
                         n_items=t["n_items"], n_new=t["n_new"], n_ext=t["n_ext"],
                         n_cls=t["n_cls"], n_unc=t["n_unc"]))
    if problems:
        print("PROBLEMS:")
        for p in problems: print(" ", p)
        raise SystemExit(1)

    with open(f"{ROOT}/census_all.tsv", "w", newline="", encoding="utf-8") as f:
        w = csv.writer(f, delimiter="\t", lineterminator="\n")
        w.writerow(HDR)
        for r in all_rows:
            w.writerow([r[h] for h in HDR])
    with open(f"{ROOT}/batch_sources.tsv", "w", newline="", encoding="utf-8") as f:
        cols = ["batch","reports","screened","audited","swarm","member","model","n_items","n_new","n_ext","n_cls","n_unc","path"]
        w = csv.writer(f, delimiter="\t", lineterminator="\n")
        w.writerow(cols)
        for p in prov:
            w.writerow([p[c] for c in cols])

    # ---- markdown output ----
    print(f"TOTAL reports={len(all_rows)}")
    T, L, A = totals(all_rows)
    print("TOTALS", T, "audited", A)
    print("LABELS", dict(L))
    print()
    print("| batch | reports | screened | audited | primary (swarm/member, model) | n_items | n_new | n_ext | n_cls | n_unc |")
    print("|---|---:|---:|---:|---|---:|---:|---:|---:|---:|")
    for p in prov:
        print(f"| {p['batch']} | {p['reports']} | {p['screened']} | {p['audited']} | {p['swarm']}/{p['member']} ({p['model'].split('/')[1]}) | {p['n_items']} | {p['n_new']} | {p['n_ext']} | {p['n_cls']} | {p['n_unc']} |")
    print(f"| **total** | **{len(all_rows)}** | **{len(all_rows)-A}** | **{A}** | | **{T['n_items']}** | **{T['n_new']}** | **{T['n_ext']}** | **{T['n_cls']}** | **{T['n_unc']}** |")
    print()
    # per volume
    vol = collections.defaultdict(list)
    for r in all_rows:
        vol[r["volume"]].append(r)
    print("| volume | reports | n_items | n_new | n_ext | n_cls | n_unc |")
    print("|---|---:|---:|---:|---:|---:|---:|")
    for v in sorted(vol, key=lambda v: -sum(int(r["n_new"]) for r in vol[v])):
        t, l, a = totals(vol[v])
        print(f"| {v} | {len(vol[v])} | {t['n_items']} | {t['n_new']} | {t['n_ext']} | {t['n_cls']} | {t['n_unc']} |")
    print()
    # label counts
    print("| label | reports |")
    print("|---|---:|")
    for lab in LABELS:
        if L.get(lab): print(f"| {lab} | {L[lab]} |")
    print()
    # top 25 by n_new
    print("| n_new / n_items | report | label | headline |")
    print("|---:|---|---|---|")
    def nk(r): return int(r["n_new"])
    for r in sorted(all_rows, key=lambda r: (-nk(r), -int(r["n_items"]), r["volume"], r["swarm_dir"]))[:30]:
        h = r["headline"].replace("|", "/")
        print(f"| {r['n_new']} / {r['n_items']} | {r['volume']}/{r['swarm_dir']} | {r['label']} | {h} |")
    print()
    # duplicate compare
    for b, info in SOURCES.items():
        for dup in info["dups"]:
            path, sw, mem, model = dup
            if not os.path.exists(path): continue
            rows = read_tsv(path)
            errs = validate(rows, b, man_by_key)
            t, l, a = totals(rows)
            prim = {(r["volume"], r["swarm_dir"]): r for r in read_tsv(info["primary"][0])}
            dup = {(r["volume"], r["swarm_dir"]): r for r in rows}
            common = set(prim) & set(dup)
            ident = sum(1 for k in common if tuple(prim[k][x] for x in ["n_items","n_new","n_ext","n_cls","n_unc","label"]) == tuple(dup[k][x] for x in ["n_items","n_new","n_ext","n_cls","n_unc","label"]))
            same_new = sum(1 for k in common if prim[k]["n_new"] == dup[k]["n_new"])
            print(f"DUP {b} {sw}/{mem} ({model.split('/')[1]}): rows={len(rows)} {t} labels={dict(l)} errs={len(errs)} | vs primary: common={len(common)} identical_tuples={ident} same_n_new={same_new}")

if __name__ == "__main__":
    main()
