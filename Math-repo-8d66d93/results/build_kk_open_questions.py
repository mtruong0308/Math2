#!/usr/bin/env python3
"""Build results/kk-open-questions.pdf from results/kk-open-questions.md.

Same pipeline as build_kk_deep_dive.py: pandoc (markdown, tex_math_single_backslash)
-> standalone .tex -> xelatex (DejaVu), with the .tex-only patches for constructs
xdvipdfmx cannot ship out.
"""
import os, subprocess, sys, shutil, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
SRC = os.path.join(HERE, 'kk-open-questions.md')
OUT_PDF = os.path.join(HERE, 'kk-open-questions.pdf')

HEADER = r"""\usepackage{amsmath,amssymb}
\newcommand{\C}{\mathbb{C}}
\newcommand{\Z}{\mathbb{Z}}
\newcommand{\Q}{\mathbb{Q}}
\newcommand{\R}{\mathbb{R}}
\newcommand{\dd}{\,\mathrm{d}}
"""

FIXES = [(r'\tilde\Box', r'\tilde{\mathbin{\Box}}'), (r'\hat\Box', r'\hat{\mathbin{\Box}}'),
         ('\u220e', r'\ensuremath{\blacksquare}'),
         ('\U0001D4B5', 'Z'), ('\U0001D4D5', 'F'), ('\U0001D4DD', 'N'),
         ('\u2192', r'\ensuremath{\rightarrow}'), ('\u2080', r'\ensuremath{_0}')]

def main():
    build = tempfile.mkdtemp(prefix='kk-oq-', dir=HERE)
    try:
        hdr = os.path.join(build, 'h.tex')
        open(hdr, 'w', encoding='utf-8').write(HEADER)
        tex = os.path.join(build, 'kk-open-questions.tex')
        cmd = ['pandoc', '-f', 'markdown+tex_math_single_backslash', SRC, '-s', '-o', tex,
               '-H', hdr, '-V', 'mainfont=DejaVu Serif', '-V', 'monofont=DejaVu Sans Mono',
               '-V', 'fontsize=10pt', '-V', 'geometry:margin=2.4cm', '--toc', '--toc-depth=2']
        r = subprocess.run(cmd, capture_output=True, text=True)
        if r.returncode != 0:
            sys.stderr.write(r.stderr[-3000:]); return r.returncode
        t = open(tex, encoding='utf-8').read()
        for a, b in FIXES:
            t = t.replace(a, b)
        open(tex, 'w', encoding='utf-8').write(t)
        for k in range(3):
            rr = subprocess.run(['xelatex', '-interaction=nonstopmode', '-halt-on-error', 'kk-open-questions.tex'],
                                cwd=build, capture_output=True, text=True)
            if rr.returncode != 0:
                sys.stdout.write(rr.stdout[-3000:]); return rr.returncode
        shutil.copyfile(os.path.join(build, 'kk-open-questions.pdf'), OUT_PDF)
        print('wrote', OUT_PDF, os.path.getsize(OUT_PDF), 'bytes')
        return 0
    finally:
        shutil.rmtree(build, ignore_errors=True)

if __name__ == '__main__':
    sys.exit(main())
