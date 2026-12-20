#!/bin/sh
# Regenerate and audit all count and certificate data. This does not invoke Lean.
set -eu
cd "$(dirname "$0")"
(
    cd heights
    "${CXX:-c++}" -O3 -std=c++17 height.cpp -o height
    trap 'rm -f height.csv.tmp' EXIT
    ./height > height.csv.tmp
    mv height.csv.tmp height.csv
)
python3 small/build_small.py
python3 benchmark.py
python3 generate.py
python3 verify.py
(cd heights && python3 audit_height.py ../counts.csv)
