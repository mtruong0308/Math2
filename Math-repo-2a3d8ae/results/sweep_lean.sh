#!/bin/sh
# Compile every Lean file in this project and record exit status and axioms.
#   sh results/sweep_lean.sh        report -> results/lean_sweep.txt
set -u
cd "$(dirname "$0")" || exit 1
OUT=lean_sweep.txt
mkdir -p .scratch/sweeplogs
printf '# Lean sweep, %s\n# columns: file<TAB>lines<TAB>exit<TAB>sorryAx<TAB>axioms\n' \
  "$(date -u +%Y-%m-%dT%H:%M:%SZ)" > "$OUT"

sweep() {
  dir=$1
  for f in "$dir"/*.lean; do
    [ -e "$f" ] || continue
    base=$(basename "$f")
    n=$(wc -l < "$f")
    log=".scratch/sweeplogs/$(printf '%s_%s' "$dir" "$base" | tr -c 'A-Za-z0-9_\n' '_').log"
    ( cd "$dir" && timeout 900 lean "$base" ) > "$log" 2>&1
    rc=$?
    if grep -q 'sorryAx' "$log"; then sor=YES; else sor=no; fi
    ax=$(grep -h 'depends on axioms' "$log" | sed 's/.*depends on axioms: *//' | sort -u | tr '\n' ';')
    [ -z "$ax" ] && ax='(none reported)'
    printf '%s/%s\t%s\t%s\t%s\t%s\n' "$dir" "$base" "$n" "$rc" "$sor" "$ax" >> "$OUT"
    printf '%-6s %-46s lines=%-5s exit=%s\n' "$dir" "$base" "$n" "$rc"
  done
}

sweep lean
sweep .
echo "SWEEP DONE"
