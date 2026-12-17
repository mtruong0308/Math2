#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 verify_kneser_structure.py > verify_kneser_structure.out
python3 verify_finite_forms.py > verify_finite_forms.out
python3 spinor_norm.py > spinor_norm.out
python3 verify_sections_profiles.py > verify_sections_profiles.out
python3 search_block_sections.py > search_block_sections.out
echo "all certificates generated"
