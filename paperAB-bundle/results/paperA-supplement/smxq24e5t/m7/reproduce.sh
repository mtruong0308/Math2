#!/usr/bin/env bash
# Reproduce every certificate in this directory.  Exact integer/Fraction/cyclotomic arithmetic.
# Runtime: ~4 minutes (census_256.py does exact isometry searches on 1309 block multisets);
# all other scripts take a few seconds.
set -euo pipefail
cd "$(dirname "$0")"
python3 verify_523.py          | tee verify_523.log
python3 cert_blocks_exact.py   | tee cert_blocks_exact.log
python3 census_256.py          | tee census_256.log
python3 census_extended.py     | tee census_extended.log
python3 check_intrinsic.py     | tee check_intrinsic.log
python3 examples.py            | tee examples.log
python3 block_families.py      | tee block_families.log
python3 formula_table.py       | tee formula_table.log
echo "ALL CERTIFICATES REPRODUCED"
