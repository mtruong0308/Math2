#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 root_family_counts.py > root_family_counts.out
python3 verify_L2_sections.py > verify_L2_sections.out
python3 verify_pU.py > verify_pU.out
sage verify_discriminant_families.sage > verify_discriminant_families.out 2>&1
sage weyl_constants.sage > weyl_constants.out 2>&1
echo "all checks passed"
