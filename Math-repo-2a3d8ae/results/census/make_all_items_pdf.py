#!/usr/bin/env python3
"""Generate results/census/ALL_CANDIDATE_NEW_ITEMS.tex: the combined item-level list
of all 12 batches (1,237 candidate-new items by batch and report, appendix of the other
451 items, index of 434 reports, shortlist of strongest proofcheck candidates)."""
import csv
from collections import defaultdict, Counter

ROOT = "results/census"
BATCHES = ["B01","B02","B03","B04","B05","B06","B07","B08","B09","B10","B11","B12"]

def tex(s):
    out = []
    for ch in s:
        if ch == "\\": out.append(r"\textbackslash{}")
        elif ch == "{": out.append(r"\{")
        elif ch == "}": out.append(r"\}")
        elif ch == "$": out.append(r"\$")
        elif ch == "&": out.append(r"\&")
        elif ch == "#": out.append(r"\#")
        elif ch == "%": out.append(r"\%")
        elif ch == "_": out.append(r"\_\allowbreak{}")
        elif ch == "^": out.append(r"\^{}")
        elif ch == "~": out.append(r"\~{}")
        elif ch in "\t\n\r": out.append(" ")
        else: out.append(ch)
    return "".join(out)

def texid(s):
    return s.replace("/", "/\\allowbreak{}").replace("_", "\\_\\allowbreak{}")

PRE = r"""\documentclass[10pt]{article}
\usepackage[a4paper,margin=1.7cm]{geometry}
\usepackage{fontspec}
\setmainfont{DejaVu Serif}
\setmonofont{DejaVu Sans Mono}[Scale=0.82]
\usepackage{xcolor}
\usepackage{longtable}
\usepackage{booktabs}
\usepackage{array}
\usepackage{fancyhdr}
\usepackage{enumitem}
\pagestyle{fancy}
\fancyhf{}
\renewcommand{\headrulewidth}{0.3pt}
\fancyhead[L]{\footnotesize Corpus census --- item-level list (all 12 batches, 1,237 candidate-new items, 27 Dec 2026)}
\fancyhead[R]{\footnotesize page \thepage}
\setlength{\parindent}{0pt}
\setlength{\parskip}{3pt}
\setlist[itemize]{leftmargin=1.1em, itemsep=1.5pt, topsep=2pt, parsep=0pt}
\newcommand{\itm}[2]{\item \textbf{#1} --- \textit{#2}.}
\begin{document}
"""

def main():
    data = {}
    T = Counter(); n_rep = 0; n_screen = 0; n_aud = 0
    for b in BATCHES:
        idx_rows = list(csv.DictReader(open(f"{ROOT}/{b}_index.tsv", newline="", encoding="utf-8"), delimiter="\t", quoting=csv.QUOTE_NONE))
        items = list(csv.DictReader(open(f"{ROOT}/{b}_items.tsv", newline="", encoding="utf-8"), delimiter="\t"))
        by = defaultdict(list)
        for it in items: by[it["idx"]].append(it)
        data[b] = (idx_rows, by)
        for r in idx_rows:
            n_rep += 1
            if r["label"] == "audited-funnel": n_aud += 1
            else: n_screen += 1
        T.update(it["class"] for it in items)
    total_items = sum(T.values())
    L = []; A = L.append
    A(PRE)
    A(r"\begin{center}")
    A(r"{\LARGE\bfseries Corpus census --- item-level list of candidate-new theorems}\\[3pt]")
    A(r"{\large All 12 batches (B01--B12): " + f"{T['new']:,}" + r" candidate-new headline items from " + f"{n_screen}" + r" screened reports}\\[2pt]")
    A(r"{\footnotesize 27 December 2026}")
    A(r"\end{center}")
    A("")
    A(r"\textbf{Totals.} " + f"{n_rep}" + r" reports in the census (" + f"{n_screen}" + r" screened here, " + f"{n_aud}" + r" funnel-audited and excluded); "
      + f"{total_items:,}" + r" headline Theorem/Proposition/Corollary items; \textbf{" + f"{T['new']:,}" + r" candidate-new} (" + f"{100*T['new']/total_items:.0f}" + r"\,\%); "
      + f"{T['ext']}" + r" extensions / sharpened archived results; " + f"{T['cls']}" + r" classical or archived; " + f"{T['unc']}" + r" undecided.")
    A("")
    A(r"\emph{Report ids} are \texttt{Bxx-NN} (batch and 1-based idx in \texttt{results/census/Bxx\_index.tsv}; "
      r"the same idx is the line number in \texttt{batches/Bxx.txt}). Each item is one headline Theorem/Proposition/Corollary as the report states it "
      r"(statement abridged to 1--3 sentences, partly paraphrased); candidate-new is a text-screen judgement, not a proof or priority check. "
      r"The item text comes from \texttt{results/census/Bxx\_items.tsv} (1,688 rows), validated per report against the census row counts.")
    A("")
    A(r"\begin{center}\footnotesize")
    A(r"\begin{tabular}{@{}lrrrrr@{}}")
    A(r"\toprule")
    A(r"batch & reports & items & candidate-new & ext & cls / unc \\")
    A(r"\midrule")
    for b in BATCHES:
        idx_rows, by = data[b]
        its = [x for v in by.values() for x in v]
        c = Counter(x["class"] for x in its)
        A(f"{b} & {len(idx_rows)} & {len(its)} & {c.get('new',0)} & {c.get('ext',0)} & {c.get('cls',0)} / {c.get('unc',0)} \\\\")
    A(r"\midrule")
    A(f"\\textbf{{total}} & \\textbf{{{n_rep}}} & \\textbf{{{total_items:,}}} & \\textbf{{{T['new']:,}}} & \\textbf{{{T['ext']}}} & \\textbf{{{T['cls']} / {T['unc']}}} \\\\")
    A(r"\bottomrule")
    A(r"\end{tabular}")
    A(r"\normalsize")
    A(r"\end{center}")
    A("")
    # strong candidates
    sc = list(csv.DictReader(open(f"{ROOT}/strong_candidates.tsv", newline="", encoding="utf-8"), delimiter="\t"))
    A(r"\section*{Strongest candidates for proofchecking (flagged shortlist)}")
    A(r"{\small Flagged from the 160 \texttt{strong-new} reports by candidate-new count and share, sharpness of the announced statements and topic diversity; full 40-report shortlist with reasons in \texttt{results/census/STRONG\_CANDIDATES.md} and \texttt{strong\_candidates.tsv}. The flags are a screening judgement --- no proof was read.}")
    A(r"\begin{center}\footnotesize")
    A(r"\begin{longtable}{@{}l>{\raggedright\arraybackslash}p{1.05cm}>{\raggedright\arraybackslash}p{5.1cm}>{\raggedright\arraybackslash}p{9.6cm}@{}}")
    A(r"\toprule")
    A(r"id & new/items & report title & why flagged \\")
    A(r"\midrule")
    A(r"\endfirsthead")
    A(r"\toprule")
    A(r"id & new/items & report title & why flagged \\")
    A(r"\midrule")
    A(r"\endhead")
    for r in sc:
        if r["priority"] not in ("1", "2"): continue
        A(f"\\textbf{{{r['report_id']}}} & {r['n_new']}/{r['n_items']} & {tex(r['title'])} & {tex(r['why'])} \\\\")
    A(r"\bottomrule")
    A(r"\end{longtable}")
    A(r"\normalsize")
    A(r"\end{center}")
    A("")
    # full index of reports
    A(r"\newpage")
    A(r"\section*{Index of the 434 reports}")
    A(r"{\footnotesize Counts of items / candidate-new / extensions / classical / undecided; \texttt{audited-funnel} rows are the 15 reports already proofchecked in the two funnels (zero counts).}")
    A(r"\begin{center}\footnotesize")
    A(r"\begin{longtable}{@{}l>{\raggedright\arraybackslash}p{5.0cm}>{\raggedright\arraybackslash}p{7.4cm}rrrrr@{}}")
    A(r"\toprule")
    A(r"id & volume / swarm\_dir & report title & items & new & ext & cls & unc \\")
    A(r"\midrule")
    A(r"\endfirsthead")
    A(r"\toprule")
    A(r"id & volume / swarm\_dir & report title & items & new & ext & cls & unc \\")
    A(r"\midrule")
    A(r"\endhead")
    for b in BATCHES:
        idx_rows, by = data[b]
        for r in idx_rows:
            rr = by.get(r["idx"], []); c = Counter(x["class"] for x in rr)
            rid = f"{b}-{int(r['idx']):02d}"
            A(f"{rid} & {texid(r['volume'])}/{texid(r['swarm_dir'])} & {tex(r['title'])} & {len(rr)} & {c.get('new',0)} & {c.get('ext',0)} & {c.get('cls',0)} & {c.get('unc',0)} \\\\")
    A(r"\bottomrule")
    A(r"\end{longtable}")
    A(r"\normalsize")
    A(r"\end{center}")
    # main listing
    A(r"\newpage")
    A(r"\section*{The " + f"{T['new']:,}" + r" candidate-new items, by batch and report}")
    for b in BATCHES:
        idx_rows, by = data[b]
        its = [x for v in by.values() for x in v]
        c = Counter(x["class"] for x in its)
        A(r"\subsection*{Batch " + b + r" --- " + f"{c.get('new',0)}" + r" candidate-new of " + f"{len(its)}" + r" items (" + f"{len(idx_rows)}" + r" reports)}")
        for r in idx_rows:
            k = r["idx"]; rr = by.get(k, [])
            new = [x for x in rr if x["class"] == "new"]
            if not new: continue
            rid = f"{b}-{int(k):02d}"
            A(r"\subsubsection*{" + rid + r" \textnormal{\texttt{" + texid(r['volume']) + "/" + texid(r['swarm_dir']) + r"}} --- " + str(len(new)) + r" candidate-new of " + str(len(rr)) + r" items}")
            A(r"{\small\textit{" + tex(r["title"]) + r"}}\par")
            A(r"\begin{itemize}")
            for x in new:
                A(r"\itm{" + tex(x["item_label"]) + "}{" + tex(x["title"]) + "} " + tex(x["statement"]))
            A(r"\end{itemize}")
    # appendix: the others
    A(r"\newpage")
    A(r"\section*{Appendix --- the other " + f"{T['ext']+T['cls']+T['unc']}" + r" headline items (" + f"{T['ext']}" + r" extensions, " + f"{T['cls']}" + r" classical, " + f"{T['unc']}" + r" undecided)}")
    A(r"{\small Items the census classifies as extensions of archived/known results (\texttt{ext}), classical/archived (\texttt{cls}) or undecided (\texttt{unc}); they complete the " + f"{total_items:,}" + r" headline items.}")
    for b in BATCHES:
        idx_rows, by = data[b]
        A(r"\subsection*{Batch " + b + r"}")
        for r in idx_rows:
            k = r["idx"]; rr = by.get(k, [])
            oth = [x for x in rr if x["class"] != "new"]
            if not oth: continue
            rid = f"{b}-{int(k):02d}"
            A(r"\subsubsection*{" + rid + r" \textnormal{\texttt{" + texid(r['volume']) + "/" + texid(r['swarm_dir']) + r"}} --- " + str(len(oth)) + r" other items}")
            A(r"\begin{itemize}")
            for x in oth:
                tag = {"ext":"extension","cls":"classical","unc":"undecided"}.get(x["class"], x["class"])
                A(r"\itm{" + tex(x["item_label"]) + " (" + tag + ")}{" + tex(x["title"]) + "} " + tex(x["statement"]))
            A(r"\end{itemize}")
    A(r"\end{document}")
    out = f"{ROOT}/ALL_CANDIDATE_NEW_ITEMS.tex"
    open(out, "w", encoding="utf-8").write("\n".join(L) + "\n")
    print("wrote", out, len(L), "lines; totals", dict(T))

if __name__ == "__main__":
    main()
