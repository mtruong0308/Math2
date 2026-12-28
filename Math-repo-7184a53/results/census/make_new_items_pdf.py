#!/usr/bin/env python3
"""Generate results/census/NEW_CANDIDATE_ITEMS.tex: the candidate-new items of the
40 post-census companion reports (swarm smy5zpf9y), from NEW_index.tsv and NEW_items.tsv.

Compile with:  cd results/census && lualatex NEW_CANDIDATE_ITEMS.tex  (twice)
"""
import csv
from collections import defaultdict, Counter

ROOT = "results/census"

def tex(s):
    out = []
    for i, ch in enumerate(s):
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
        elif ch == "\u2113": out.append(r"$\ell$")
        elif ch == "\u2216": out.append(r"\textbackslash{}")
        elif ch in "\t\n\r": out.append(" ")
        else: out.append(ch)
        if ch in "=+\u2212-()[]/,;:\u00b7\u00d7\u2192\u2265\u2264\u223c\u2248" and i < len(s) - 1 and s[i+1] != " ":
            out.append(r"\allowbreak{}")
    return "".join(out)

_GREEK = {"alpha":"\u03b1","beta":"\u03b2","gamma":"\u03b3","delta":"\u03b4","epsilon":"\u03b5","varepsilon":"\u03b5","zeta":"\u03b6","eta":"\u03b7","theta":"\u03b8","lambda":"\u03bb","mu":"\u03bc","nu":"\u03bd","xi":"\u03be","pi":"\u03c0","rho":"\u03c1","sigma":"\u03c3","tau":"\u03c4","phi":"\u03c6","varphi":"\u03c6","chi":"\u03c7","psi":"\u03c8","omega":"\u03c9","Gamma":"\u0393","Delta":"\u0394","Theta":"\u0398","Lambda":"\u039b","Xi":"\u039e","Pi":"\u03a0","Sigma":"\u03a3","Phi":"\u03a6","Psi":"\u03a8","Omega":"\u03a9"}
_OPS = {"ge":"\u2265","le":"\u2264","times":"\u00d7","cdot":"\u00b7","log":" log ","to":"\u2192","infty":"\u221e","pm":"\u00b1","sim":"\u223c","approx":"\u2248","neq":"\u2260","in":"\u2208","mapsto":"\u21a6","partial":"\u2202","nabla":"\u2207","infty":"\u221e"}

def demath(s):
    import re
    s = s.replace(r"\(\[", "$").replace(r"\)", "$") if False else s
    def repl(m):
        name = m.group(1)
        if name in _GREEK: return _GREEK[name]
        if name in _OPS: return _OPS[name]
        if name in ("left","right","bigl","bigr","Bigl","Bigr"): return ""
        if name == "\\": return " "
        return m.group(0)
    s = re.sub(r"\\([A-Za-z]+)", repl, s)
    s = s.replace("$", "").replace(r"\(", "").replace(r"\)", "")
    return s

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
\fancyhead[L]{\footnotesize Post-census screen --- candidate-new items (40 reports, 140 candidate-new, 27 Dec 2026)}
\fancyhead[R]{\footnotesize page \thepage}
\setlength{\parindent}{0pt}
\setlength{\parskip}{3pt}
\setlength{\emergencystretch}{3em}
\tolerance=3000
\setlist[itemize]{leftmargin=1.1em, itemsep=1.5pt, topsep=2pt, parsep=0pt}
\newcommand{\itm}[2]{\item \textbf{#1} --- \textit{#2}.}
\begin{document}
"""

VOL_SHORT = {
    "fractional_krein_space_findings_iii": "fractional\\_krein\\_space\\_findings\\_iii",
}

def main():
    idx = list(csv.DictReader(open(f"{ROOT}/NEW_index.tsv", newline="", encoding="utf-8"), delimiter="\t"))
    items = list(csv.DictReader(open(f"{ROOT}/NEW_items.tsv", newline="", encoding="utf-8"), delimiter="\t"))
    assert len(idx) == 40 and len(items) == 171, (len(idx), len(items))
    by = defaultdict(list)
    for it in items:
        by[it["idx"]].append(it)
    T = Counter(it["class"] for it in items)
    labels = Counter(r["label"] for r in idx)
    vols = []
    for r in idx:
        if r["volume"] not in vols: vols.append(r["volume"])
    L = []; A = L.append
    A(PRE)
    A(r"\begin{center}")
    A(r"{\LARGE\bfseries Post-census screen --- candidate-new items}\\[3pt]")
    A(r"{\large 40 companion reports from six findings volumes: 140 candidate-new headline items}\\[2pt]")
    A(r"{\footnotesize 27 December 2026 --- screen swarm \texttt{smy5zpf9y}; screen report \texttt{NEW\_SCREEN.md}}\\[2pt]")
    A(r"\end{center}")
    A("")
    A(r"\textbf{Totals.} 40 reports; 171 headline Theorem/Proposition/Corollary items (the screen counts); "
      r"\textbf{140 candidate-new} ("
      + f"{100*T['new']/len(items):.0f}" + r"\,\%); "
      + f"{T['ext']}" + r" extensions / sharpened archived results; " + f"{T['cls']}" + r" classical or archived; "
      + f"{T['unc']}" + r" undecided. Report labels: \textbf{" + f"{labels.get('strong-new',0)}" + r" strong-new}, "
      + f"{labels.get('modest-new',0)}" + r" modest-new, " + f"{labels.get('mixed',0)}" + r" mixed, "
      + f"{labels.get('extension-only',0)}" + r" extension-only. 39 of the 40 reports carry at least one candidate-new item "
      r"(the exception is idx 7, extension-only).")
    A("")
    A(r"\emph{Scope and status.} These are the 40 companion reports that postdate the 434-report census "
      r"(the census in \texttt{results/census/} is unchanged); the screen protocol is \texttt{results/census/README.md} "
      r"(screening only: no proofchecking, no literature search). Candidate-new is a text-screen judgement, "
      r"not a proof or priority check. Source copies: \texttt{results/census/sources\_new/<volume>/<swarm\_dir>/report.md}. "
      r"Item text comes from \texttt{results/census/NEW\_items.tsv} (171 rows, validated per report against "
      r"\texttt{NEW\_index.tsv}); each statement is 1--3 sentences, partly paraphrased. "
      r"Per-report counts, labels, the flagged labels to check and the next priority-audit shortlist are in "
      r"\texttt{NEW\_SCREEN.md} and \texttt{LABEL\_CHECK\_AND\_NEXT\_AUDIT.md}; the 26 shortlisted targets are in "
      r"\texttt{NEXT\_PRIORITY\_TARGETS.md}.")
    A("")
    # by volume table
    A(r"\begin{center}\footnotesize")
    A(r"\begin{tabular}{@{}lrrrrrr@{}}")
    A(r"\toprule")
    A(r"volume & reports & items & candidate-new & ext & cls & unc \\")
    A(r"\midrule")
    for v in vols:
        rows = [r for r in idx if r["volume"] == v]
        its = [it for r in rows for it in by.get(r["idx"], [])]
        c = Counter(x["class"] for x in its)
        A(f"{texid(v)} & {len(rows)} & {len(its)} & {c.get('new',0)} & {c.get('ext',0)} & {c.get('cls',0)} & {c.get('unc',0)} \\\\")
    A(r"\midrule")
    A(f"\\textbf{{total}} & \\textbf{{40}} & \\textbf{{{len(items)}}} & \\textbf{{{T['new']}}} & \\textbf{{{T['ext']}}} & \\textbf{{{T['cls']}}} & \\textbf{{{T['unc']}}} \\\\")
    A(r"\bottomrule")
    A(r"\end{tabular}")
    A(r"\normalsize")
    A(r"\end{center}")
    A("")
    # index of the 40 reports
    A(r"\section*{Index of the 40 reports}")
    A(r"{\footnotesize \texttt{idx} is the row of \texttt{NEW\_index.tsv}; counts are items / candidate-new / extensions / classical / undecided.}")
    A(r"\begin{center}\footnotesize")
    A(r"\begin{longtable}{@{}r>{\raggedright\arraybackslash}p{3.4cm}>{\raggedright\arraybackslash}p{5.0cm}rrrrrl@{}}")
    A(r"\toprule")
    A(r"idx & volume / swarm\_dir & report title & items & new & ext & cls & unc & label \\")
    A(r"\midrule")
    A(r"\endfirsthead")
    A(r"\toprule")
    A(r"idx & volume / swarm\_dir & report title & items & new & ext & cls & unc & label \\")
    A(r"\midrule")
    A(r"\endhead")
    for r in idx:
        rr = by.get(r["idx"], []); c = Counter(x["class"] for x in rr)
        A(f"{r['idx']} & {texid(r['volume'])}/{texid(r['swarm_dir'])} & {tex(demath(r['title']))} & {len(rr)} & {c.get('new',0)} & {c.get('ext',0)} & {c.get('cls',0)} & {c.get('unc',0)} & {r['label']} \\\\")
    A(r"\bottomrule")
    A(r"\end{longtable}")
    A(r"\normalsize")
    A(r"\end{center}")
    # main listing by volume
    A(r"\newpage")
    A(r"\section*{The 140 candidate-new items, by volume and report}")
    for v in vols:
        rows = [r for r in idx if r["volume"] == v]
        its = [it for r in rows for it in by.get(r["idx"], [])]
        c = Counter(x["class"] for x in its)
        A(r"\subsection*{Volume \texttt{" + texid(v) + r"} --- " + f"{c.get('new',0)}" + r" candidate-new of " + f"{len(its)}" + r" items (" + f"{len(rows)}" + r" reports)}")
        for r in rows:
            k = r["idx"]; rr = by.get(k, [])
            new = [x for x in rr if x["class"] == "new"]
            if not new: continue
            A(r"\subsubsection*{idx " + k + r" \textnormal{\texttt{" + texid(r['swarm_dir']) + r"}} --- " + str(len(new)) + r" candidate-new of " + str(len(rr)) + r" items --- " + r["label"] + r"}")
            A(r"{\small\textit{" + tex(demath(r["title"])) + r"}. Headline: " + tex(r["headline"]) + r"}\par")
            A(r"\begin{itemize}")
            for x in new:
                A(r"\itm{" + tex(x["item_label"]) + "}{" + tex(x["title"]) + "} " + tex(x["statement"]))
            A(r"\end{itemize}")
    # appendix
    oth = [it for it in items if it["class"] != "new"]
    A(r"\newpage")
    A(r"\section*{Appendix --- the other " + str(len(oth)) + r" headline items (" + f"{T['ext']}" + r" extensions, " + f"{T['cls']}" + r" classical)}")
    A(r"{\small Items the screen classifies as extensions of known/archived results (\texttt{ext}) or classical/archived (\texttt{cls}); they complete the 171 headline items. No undecided (\texttt{unc}) items.}")
    for r in idx:
        k = r["idx"]; rr = by.get(k, [])
        o = [x for x in rr if x["class"] != "new"]
        if not o: continue
        A(r"\subsubsection*{idx " + k + r" \textnormal{\texttt{" + texid(r['volume']) + "/" + texid(r['swarm_dir']) + r"}} --- " + str(len(o)) + r" other items}")
        A(r"\begin{itemize}")
        for x in o:
            tag = {"ext": "extension", "cls": "classical", "unc": "undecided"}.get(x["class"], x["class"])
            A(r"\itm{" + tex(x["item_label"]) + " (" + tag + ")}{" + tex(x["title"]) + "} " + tex(x["statement"]))
        A(r"\end{itemize}")
    A(r"\end{document}")
    out = f"{ROOT}/NEW_CANDIDATE_ITEMS.tex"
    open(out, "w", encoding="utf-8").write("\n".join(L) + "\n")
    print("wrote", out, len(L), "lines; totals", dict(T), "labels", dict(labels))

if __name__ == "__main__":
    main()
