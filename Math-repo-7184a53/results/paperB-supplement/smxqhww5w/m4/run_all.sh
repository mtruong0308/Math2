#!/bin/bash
set -e
cd "$(dirname "$0")"
python3 symbolic_family.py > symbolic_family.out
python3 certificate_family.py > certificate_family.out
python3 verify_reflection_cases.py > verify_reflection_cases.out
echo "All certificates generated:"
ls -l symbolic_family.out certificate_family.out verify_reflection_cases.out
