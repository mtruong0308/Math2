#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export TMPDIR="$PWD/.sage_tmp"
mkdir -p "$TMPDIR"
python3 certify_carry.py > certify_carry.out
python3 verify_five_forms.py > verify_five_forms.out
python3 verify_Lp.py > verify_Lp.out
timeout 900 sage verify_rank15.sage > verify_rank15.out
timeout 1800 sage verify_rank17.sage > verify_rank17.out
timeout 900 sage verify_H2.sage > verify_H2.out
timeout 600 sage verify_ADE_split.sage > verify_ADE_split.out
timeout 600 sage verify_four_case.sage > verify_four_case.out
echo "ALL CERTIFICATES PASSED"
