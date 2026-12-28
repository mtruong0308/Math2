#!/usr/bin/env python3
"""Generate results/census/B08_CANDIDATE_NEW_ITEMS.tex from results/census/B08_items.tsv
and results/census/B08_index.tsv.  Compile:  cd results/census && lualatex B08_CANDIDATE_NEW_ITEMS.tex
"""
import csv, os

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

def main():
    rows = list(csv.DictReader(open(f"{ROOT}/B08_items.tsv", newline="", encoding="utf-8"), delimiter="\t"))
    idx_rows = list(csv.DictReader(open(f"{ROOT}/B08_index.tsv", newline="", encoding="utf-8"), delimiter="\t", quoting=csv.QUOTE_NONE))
    idx = {r["idx"]: r for r in idx_rows}
    assert len(idx_rows) == 37 and len(rows) == 172, (len(idx_rows), len(rows))
    from collections import defaultdict, Counter
    by = defaultdict(list)
    for r in rows: by[r["idx"]].append(r)
    tot = Counter(r["class"] for r in rows)
    assert tot["new"] == 136 and tot["ext"] == 28 and tot["cls"] == 8 and tot["unc"] == 0, tot
    L = []; A = L.append
    A(r"""\documentclass[10pt]{article}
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
\fancyhead[L]{\footnotesize B08 --- candidate-new items at item level (37 reports, 27 Dec 2026)}
\fancyhead[R]{\footnotesize page \thepage}
\setlength{\parindent}{0pt}
\setlength{\parskip}{3pt}
\setlist[itemize]{leftmargin=1.1em, itemsep=1.5pt, topsep=2pt, parsep=0pt}
\newcommand{\itm}[2]{\item \textbf{#1} --- \textit{#2}.}
\begin{document}
\begin{center}
{\LARGE\bfseries B08 --- candidate-new items, report by report}\\[3pt]
{\large The 136 candidate-new headline items from the 37 reports of census batch B08}\\[2pt]
{\footnotesize 27 December 2026}
\end{center}

\vspace{2pt}
\textbf{Totals.} 37 reports; 172 headline Theorem/Proposition/Corollary items; \textbf{136 candidate-new}
(79\,\%); 28 extensions / sharpened archived results; 8 classical or archived; 0 undecided.
The accepted B08 census row fixes the per-report counts and the class of each item; the item labels,
titles and statements are taken from the reports themselves (each statement abridged to 1--3 sentences,
partly paraphrased).

\emph{Candidate-new} is a text-screen judgement (title, abstract / summary, headline statements):
not classical textbook material, not quoted from an archive report, not a named known theorem.
No proof was checked and no literature search was run. Every item below is one headline
Theorem/Proposition/Corollary as the report states it; lemmas, remarks and body-only corollaries are
not listed.

\vspace{3pt}
\begin{center}
\footnotesize
\begin{longtable}{@{}r>{\raggedright\arraybackslash}p{5.0cm}>{\raggedright\arraybackslash}p{6.9cm}rrrrr@{}}
\toprule
idx & volume / swarm\_dir & report title & items & new & ext & cls & unc \\
\midrule
\endfirsthead
\toprule
idx & volume / swarm\_dir & report title & items & new & ext & cls & unc \\
\midrule
\endhead
""")
    for r in idx_rows:
        k = r["idx"]
        rr = by[k]
        c = Counter(x["class"] for x in rr)
        A(f"{k} & {texid(r['volume'])}/{texid(r['swarm_dir'])} & {tex(r['title'])} & {len(rr)} & {c.get('new',0)} & {c.get('ext',0)} & {c.get('cls',0)} & {c.get('unc',0)} \\\\")
    A(r"""\bottomrule
\end{longtable}
\normalsize
\end{center}

\newpage
\section*{The 136 candidate-new items}
""")
    for r in idx_rows:
        k = r["idx"]; rr = by[k]
        new = [x for x in rr if x["class"] == "new"]
        if not new: continue
        A(r"\subsection*{" + k + r". \texttt{" + texid(r['volume']) + "/" + texid(r['swarm_dir']) + "} --- " + str(len(new)) + " candidate-new of " + str(len(rr)) + " items}")
        A(r"{\small\textit{" + tex(r["title"]) + r"}}\par")
        A(r"\begin{itemize}")
        for x in new:
            A(r"\itm{" + tex(x["item_label"]) + "}{" + tex(x["title"]) + "} " + tex(x["statement"]))
        A(r"\end{itemize}")
    A(r"\newpage")
    A(r"\section*{Appendix --- the other 36 headline items (28 extensions, 8 classical)}")
    A(r"{\small These are the B08 items the census classifies as extensions of archived/known results (\texttt{ext}) or as classical/archived (\texttt{cls}); they complete the 172 headline items.}")
    for r in idx_rows:
        k = r["idx"]; rr = by[k]
        oth = [x for x in rr if x["class"] != "new"]
        if not oth: continue
        A(r"\subsection*{" + k + r". \texttt{" + texid(r['volume']) + "/" + texid(r['swarm_dir']) + "} --- " + str(len(oth)) + " other items}")
        A(r"\begin{itemize}")
        for x in oth:
            tag = {"ext":"extension","cls":"classical","unc":"undecided"}.get(x["class"], x["class"])
            A(r"\itm{" + tex(x["item_label"]) + " (" + tag + ")}{" + tex(x["title"]) + "} " + tex(x["statement"]))
        A(r"\end{itemize}")
    A(r"\end{document}")
    out = f"{ROOT}/B08_CANDIDATE_NEW_ITEMS.tex"
    open(out, "w", encoding="utf-8").write("\n".join(L) + "\n")
    print("wrote", out, len(L), "lines; totals", dict(tot))

if __name__ == "__main__":
    main()
