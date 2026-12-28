#!/bin/bash
# Regenerate results/kphi_out/ from the r=phi cone-sum report scripts.
set -e
cd "$(dirname "$0")"
mkdir -p kphi_out
python3 k1_normalisation.py > kphi_out/k1_normalisation.txt
python3 k2_phi_certificate.py > kphi_out/k2_phi_certificate.txt
python3 k3_quadratic.py > kphi_out/k3_quadratic.txt
echo "all scripts finished"
