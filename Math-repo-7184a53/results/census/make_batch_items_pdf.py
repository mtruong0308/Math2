#!/usr/bin/env python3
"""Generate results/census/<Bxx>_CANDIDATE_NEW_ITEMS.tex from <Bxx>_items.tsv and <Bxx>_index.tsv.
Usage: python3 make_batch_items_pdf.py B01 [B02 ...]
Compile: cd results/census && lualatex <Bxx>_CANDIDATE_NEW_ITEMS.tex
"""
import csv, sys
from collections import defaultdict, Counter

ROOT = "results/census"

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
\usepackage[a4paper,margin=1.75cm]{geometry}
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
\fancyhead[L]{\footnotesize __B__ --- candidate-new items at item level (__N__ reports, 27 Dec 2026)}
\fancyhead[R]{\footnotesize page \thepage}
\setlength{\parindent}{0pt}
\setlength{\parskip}{3pt}
\setlist[itemize]{leftmargin=1.1em, itemsep=1.5pt, topsep=2pt, parsep=0pt}
\newcommand{\itm}[2]{\item \textbf{#1} --- \textit{#2}.}
\begin{document}
"""

def one(batch):
    rows = list(csv.DictReader(open(f"{ROOT}/{batch}_items.tsv", newline="", encoding="utf-8"), delimiter="\t"))
    idx_rows = list(csv.DictReader(open(f"{ROOT}/{batch}_index.tsv", newline="", encoding="utf-8"), delimiter="\t", quoting=csv.QUOTE_NONE))
    assert len(idx_rows) == len({r["idx"] for r in idx_rows})
    by = defaultdict(list)
    for r in rows: by[r["idx"]].append(r)
    tot = Counter(r["class"] for r in rows)
    n_items = len(rows); n_rep = len(idx_rows)
    A = []; L = A.append
    L(PRE.replace("__B__", batch).replace("__N__", str(n_rep)))
    L(r"\begin{center}")
    L(r"{\LARGE\bfseries " + batch + r" --- candidate-new items, report by report}\\[3pt]")
    L(r"{\large The " + f"{tot['new']}" + r" candidate-new headline items from the " + f"{n_rep}" + r" reports of census batch " + batch + r"}\\[2pt]")
    L(r"{\footnotesize 27 December 2026}")
    L(r"\end{center}")
    L("")
    L(r"\textbf{Totals.} " + f"{n_rep}" + r" reports; " + f"{n_items}" + r" headline Theorem/Proposition/Corollary items; \textbf{" + f"{tot['new']}" + r" candidate-new}"
      + r" (" + f"{100*tot['new']/max(n_items,1):.0f}" + r"\,\%); " + f"{tot['ext']}" + r" extensions / sharpened archived results; " + f"{tot['cls']}" + r" classical or archived; " + f"{tot['unc']}" + r" undecided.")
    L(r"The accepted " + batch + r" census row fixes the per-report counts and the class of each item; the item labels,")
    L(r"titles and statements are taken from the reports themselves (each statement abridged to 1--3 sentences, partly paraphrased).")
    L("")
    L(r"\emph{Candidate-new} is a text-screen judgement (title, abstract / summary, headline statements):")
    L(r"not classical textbook material, not quoted from an archive report, not a named known theorem.")
    L(r"No proof was checked and no literature search was run. Every item below is one headline")
    L(r"Theorem/Proposition/Corollary as the report states it; lemmas, remarks and body-only corollaries are not listed.")
    L("")
    L(r"\begin{center}\footnotesize")
    L(r"\begin{longtable}{@{}r>{\raggedright\arraybackslash}p{5.0cm}>{\raggedright\arraybackslash}p{6.9cm}rrrrr@{}}")
    L(r"\toprule")
    L(r"idx & volume / swarm\_dir & report title & items & new & ext & cls & unc \\")
    L(r"\midrule")
    L(r"\endfirsthead")
    L(r"\toprule")
    L(r"idx & volume / swarm\_dir & report title & items & new & ext & cls & unc \\")
    L(r"\midrule")
    L(r"\endhead")
    for r in idx_rows:
        k = r["idx"]; rr = by.get(k, [])
        c = Counter(x["class"] for x in rr)
        L(f"{k} & {texid(r['volume'])}/{texid(r['swarm_dir'])} & {tex(r['title'])} & {len(rr)} & {c.get('new',0)} & {c.get('ext',0)} & {c.get('cls',0)} & {c.get('unc',0)} \\\\")
    L(r"\bottomrule")
    L(r"\end{longtable}")
    L(r"\normalsize")
    L(r"\end{center}")
    L("")
    L(r"\newpage")
    L(r"\section*{The " + f"{tot['new']}" + r" candidate-new items}")
    L("")
    for r in idx_rows:
        k = r["idx"]; rr = by.get(k, [])
        new = [x for x in rr if x["class"] == "new"]
        if not new: continue
        L(r"\subsection*{" + k + r". \texttt{" + texid(r['volume']) + "/" + texid(r['swarm_dir']) + "} --- " + str(len(new)) + " candidate-new of " + str(len(rr)) + " items}")
        L(r"{\small\textit{" + tex(r["title"]) + r"}}\par")
        L(r"\begin{itemize}")
        for x in new:
            L(r"\itm{" + tex(x["item_label"]) + "}{" + tex(x["title"]) + "} " + tex(x["statement"]))
        L(r"\end{itemize}")
    L("")
    L(r"\newpage")
    L(r"\section*{Appendix --- the other " + f"{tot['ext']+tot['cls']+tot['unc']}" + r" headline items (" + f"{tot['ext']}" + r" extensions, " + f"{tot['cls']}" + r" classical, " + f"{tot['unc']}" + r" undecided)}")
    L(r"{\small These are the " + batch + r" items the census classifies as extensions of archived/known results (\texttt{ext}), classical/archived (\texttt{cls}) or undecided (\texttt{unc}); they complete the " + f"{n_items}" + r" headline items.}")
    for r in idx_rows:
        k = r["idx"]; rr = by.get(k, [])
        oth = [x for x in rr if x["class"] != "new"]
        if not oth: continue
        L(r"\subsection*{" + k + r". \texttt{" + texid(r['volume']) + "/" + texid(r['swarm_dir']) + "} --- " + str(len(oth)) + " other items}")
        L(r"\begin{itemize}")
        for x in oth:
            tag = {"ext":"extension","cls":"classical","unc":"undecided"}.get(x["class"], x["class"])
            L(r"\itm{" + tex(x["item_label"]) + " (" + tag + ")}{" + tex(x["title"]) + "} " + tex(x["statement"]))
        L(r"\end{itemize}")
    L(r"\end{document}")
    out = f"{ROOT}/{batch}_CANDIDATE_NEW_ITEMS.tex"
    open(out, "w", encoding="utf-8").write("\n".join(A) + "\n")
    print("wrote", out, "items", n_items, "new", tot["new"])

if __name__ == "__main__":
    for b in sys.argv[1:]:
        one(b)
