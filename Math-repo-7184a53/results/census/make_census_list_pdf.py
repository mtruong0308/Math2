#!/usr/bin/env python3
"""Generate results/census/CENSUS_LIST.tex from results/census/census_all.tsv.

Compile with:  cd results/census && lualatex CENSUS_LIST.tex  (twice)
"""
import csv, collections, os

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
        elif ch == "\t": out.append(" ")
        elif ch == "\n": out.append(" ")
        else: out.append(ch)
    return "".join(out)

def texid(s):
    # allow breaks after separators in long identifiers
    s2 = s.replace("/", "/\\allowbreak{}").replace("_", "\\_\\allowbreak{}")
    return s2

def main():
    rows = list(csv.DictReader(open(f"{ROOT}/census_all.tsv", newline="", encoding="utf-8"), delimiter="\t"))
    assert len(rows) == 434
    F = ["n_items","n_new","n_ext","n_cls","n_unc"]
    T = {f: sum(int(r[f]) for r in rows) for f in F}
    aud = sum(1 for r in rows if r["label"] == "audited-funnel")
    by_batch = collections.defaultdict(list)
    for r in rows: by_batch[r["batch"]].append(r)
    labs = ["strong-new","modest-new","extension-only","classical-audit","mixed","cannot-tell","audited-funnel"]
    lab_count = collections.Counter(r["label"] for r in rows)
    L = []
    A = L.append
    A(r"""\documentclass[9pt]{article}
\usepackage[a4paper,landscape,margin=1.25cm]{geometry}
\usepackage{fontspec}
\setmainfont{DejaVu Serif}
\setmonofont{DejaVu Sans Mono}[Scale=0.82]
\usepackage{longtable}
\usepackage{booktabs}
\usepackage{array}
\usepackage{xcolor}
\usepackage{colortbl}
\usepackage{fancyhdr}
\definecolor{hdr}{gray}{0.90}
\pagestyle{fancy}
\fancyhf{}
\renewcommand{\headrulewidth}{0.3pt}
\fancyhead[L]{\footnotesize Corpus census --- candidate-new items and others (434 reports, 27 Dec 2026)}
\fancyhead[R]{\footnotesize page \thepage}
\setlength{\parindent}{0pt}
\setlength{\parskip}{2pt}
\setlength{\tabcolsep}{3pt}
\renewcommand{\arraystretch}{1.05}
\begin{document}
\begin{center}
{\LARGE\bfseries Corpus census --- candidate-new items and others}\\[2pt]
{\large 434 reports of 53 findings volumes, screened 27 December 2026}
\end{center}

\begingroup\footnotesize
\vspace{2pt}
\textbf{Totals over all 434 reports (15 funnel-audited reports are counted as zero, label \texttt{audited-funnel}).}

\begin{center}
\begin{tabular}{lr}
\toprule
measure & count \\
\midrule
reports & 434 \\
-- screened in this census & 419 \\
-- already proofchecked in the two funnels (excluded) & 15 \\
headline theorem-type items ($n_{\mathrm{items}}$) & """ + f"{T['n_items']:,}" + r""" \\
\textbf{candidate-new items} ($n_{\mathrm{new}}$) & \textbf{""" + f"{T['n_new']:,}" + r"""} \\
extensions / sharpened versions of known or archived results ($n_{\mathrm{ext}}$) & """ + f"{T['n_ext']:,}" + r""" \\
classical / archived / restatements / audit ($n_{\mathrm{cls}}$) & """ + f"{T['n_cls']:,}" + r""" \\
undecided ($n_{\mathrm{unc}}$) & """ + f"{T['n_unc']}" + r""" \\
\bottomrule
\end{tabular}
\end{center}

\textbf{How to read.} \emph{candidate-new} ($n_{\mathrm{new}}$) is a screening judgement from the report's title, abstract / ``Summary of results'' and headline Theorem/Proposition/Corollary statements: not classical textbook material, not quoted from the archive or another report, not a named known theorem. \emph{extensions} ($n_{\mathrm{ext}}$) are extensions or sharpened versions of known/archived results; \emph{classical} ($n_{\mathrm{cls}}$) are classical/archived/restatement/audit items; \emph{undecided} is $n_{\mathrm{unc}}$. No proof was checked and no literature search was run for this count; it is not a priority claim. Counts are per report and are not deduplicated across reports. Labels are per report: \texttt{strong-new}, \texttt{modest-new}, \texttt{extension-only}, \texttt{classical-audit}, \texttt{mixed}, \texttt{cannot-tell}, \texttt{audited-funnel}. The screeners recorded one headline per report; they did not enumerate every item --- the item-level basis is the \texttt{notes} column of \texttt{results/census/census\_all.tsv}.

\vspace{2pt}
\textbf{Batch totals (primary screen per batch).}

\begin{center}
\begin{tabular}{lrrrrrrrr}
\toprule
batch & reports & screened & audited & $n_{\mathrm{items}}$ & $n_{\mathrm{new}}$ & $n_{\mathrm{ext}}$ & $n_{\mathrm{cls}}$ & $n_{\mathrm{unc}}$ \\
\midrule
""")
    for b in sorted(by_batch):
        rs = by_batch[b]
        t = {f: sum(int(r[f]) for r in rs) for f in F}
        a = sum(1 for r in rs if r["label"] == "audited-funnel")
        A(f"{b} & {len(rs)} & {len(rs)-a} & {a} & {t['n_items']} & {t['n_new']} & {t['n_ext']} & {t['n_cls']} & {t['n_unc']} \\\\")
    A(f"\\textbf{{total}} & \\textbf{{{len(rows)}}} & \\textbf{{{len(rows)-aud}}} & \\textbf{{{aud}}} & \\textbf{{{T['n_items']:,}}} & \\textbf{{{T['n_new']:,}}} & \\textbf{{{T['n_ext']:,}}} & \\textbf{{{T['n_cls']}}} & \\textbf{{{T['n_unc']}}} \\\\")
    A(r"""\bottomrule
\end{tabular}
\end{center}

\textbf{Reports by label.}

\begin{center}
\begin{tabular}{lrrrrrrr}
\toprule
label & strong-new & modest-new & extension-only & classical-audit & mixed & cannot-tell & audited-funnel \\
\midrule
reports & """ + " & ".join(str(lab_count.get(l, 0)) for l in labs) + r""" \\
\bottomrule
\end{tabular}
\end{center}

\textbf{Screener spread.} Five batches were screened twice independently (B01, B04, B09, B10, B11; 185 reports). Replacing the primary screen by the second screen on all five raises the candidate-new total from 1,237 to 1,341; a blind recount of a 25-report B12 sample came out 14\,\% lower than its first screen. See \texttt{results/census/CENSUS.md} \S5.

\endgroup
\newpage
\section*{Full listing: all 434 reports by batch}
\footnotesize
In each table: report = volume / swarm\_dir. The five count columns are $n_{\mathrm{items}}$, $n_{\mathrm{new}}$, $n_{\mathrm{ext}}$, $n_{\mathrm{cls}}$, $n_{\mathrm{unc}}$. Batch subtotal rows are shown in bold.
""")
    TOT = r"\textbf{%s}"
    for b in sorted(by_batch):
        rs = by_batch[b]
        t = {f: sum(int(r[f]) for r in rs) for f in F}
        A(r"\subsection*{Batch " + b + ": " + str(len(rs)) + " reports; totals " + f"{t['n_items']} / {t['n_new']} / {t['n_ext']} / {t['n_cls']} / {t['n_unc']}" + r" (items / new / ext / cls / unc)}")
        A(r"\begin{longtable}{@{}>{\raggedright\arraybackslash}p{5.6cm}rrrrr>{\raggedright\arraybackslash}p{1.75cm}>{\raggedright\arraybackslash}p{15.0cm}@{}}")
        A(r"\toprule")
        A(r"report (volume / swarm\_dir) & $n_{\mathrm{items}}$ & $n_{\mathrm{new}}$ & $n_{\mathrm{ext}}$ & $n_{\mathrm{cls}}$ & $n_{\mathrm{unc}}$ & label & headline \\")
        A(r"\midrule")
        A(r"\endfirsthead")
        A(r"\toprule")
        A(r"report (volume / swarm\_dir) & $n_{\mathrm{items}}$ & $n_{\mathrm{new}}$ & $n_{\mathrm{ext}}$ & $n_{\mathrm{cls}}$ & $n_{\mathrm{unc}}$ & label & headline \\")
        A(r"\midrule")
        A(r"\endhead")
        A(r"\midrule \multicolumn{8}{r}{\footnotesize continued on next page} \\")
        A(r"\endfoot")
        A(r"\bottomrule")
        A(r"\endlastfoot")
        for r in rs:
            hl = tex(r["headline"])
            if r["label"] == "audited-funnel":
                hl = r"\emph{funnel-audited, excluded}"
            A(f"{texid(r['volume'])}/{texid(r['swarm_dir'])} & {r['n_items']} & {r['n_new']} & {r['n_ext']} & {r['n_cls']} & {r['n_unc']} & {r['label']} & {hl} \\\\")
        A(f"\\midrule \\textbf{{batch {b} total}} & \\textbf{{{t['n_items']}}} & \\textbf{{{t['n_new']}}} & \\textbf{{{t['n_ext']}}} & \\textbf{{{t['n_cls']}}} & \\textbf{{{t['n_unc']}}} & & \\\\")
        A(r"\end{longtable}")
        A(r"\normalsize")
    A(r"\end{document}")
    out = f"{ROOT}/CENSUS_LIST.tex"
    open(out, "w", encoding="utf-8").write("\n".join(L) + "\n")
    print("wrote", out, len(L), "lines")

if __name__ == "__main__":
    main()
