#!/bin/sh
# Clean rebuild of every generated artifact of this project, from results/.
#   ./rebuild.sh quick   Lean, figures, identities, nine quadratic values, paper.
#   ./rebuild.sh full    also the slow reduction check and the L(Q) plateau scan.
set -u
HERE=$(cd "$(dirname "$0")" && pwd)
MODE=${1:-quick}
fail=0
step() { printf '\n== %s\n' "$1"; }
bad() { echo "   FAILED"; fail=1; }

step "Lean development"
( cd "$HERE/lean" && lean phi_rapidity.lean ) && echo "   exit 0" || bad

step "figures (four vector PDFs)"
( cd "$HERE/figs" && python3 make_all_figs.py ) || bad

step "identities (phi_rapidity_check.py)"
( cd "$HERE" && python3 phi_rapidity_check.py > /dev/null ) && echo "   FAILURES: none" || bad

step "numerics: nine quadratic values"
( cd "$HERE/numerics" && python3 quadratic_table.py "${QMAX:-10000000}" | tail -12 ) || bad

if [ "$MODE" = "full" ]; then
  step "numerics: one-term-per-denominator reduction (slow, ~minutes)"
  ( cd "$HERE/numerics" && timeout 900 python3 step1_validate.py > /dev/null ) \
      && echo "   ok" || { echo "   FAILED or timed out (900 s)"; fail=1; }
  step "numerics: L(Q) plateau scan (slow)"
  ( cd "$HERE/numerics" && timeout 900 python3 limits.py "${QMAX_LIMITS:-1000000}" | tail -4 ) \
      && echo "   ok" || { echo "   FAILED or timed out"; fail=1; }
fi

step "paper"
( cd "$HERE/tex" && latexmk -pdf -interaction=nonstopmode rapidity.tex > /dev/null 2>&1 \
  && cp rapidity.pdf "$HERE/rapidity.pdf" ) && echo "   results/rapidity.pdf rebuilt" || bad

printf '\n'
if [ $fail = 0 ]; then echo "ALL STEPS OK"; else echo "SOME STEPS FAILED"; fi
exit $fail
