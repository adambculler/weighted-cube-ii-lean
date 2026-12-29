#!/bin/sh
set -eu
export LEAN_PATH=.:${LEAN_PATH:-}
for n in Expansion Spectral Parity RealMatching Swap Gap Sharp SignedCube Perfect Columns Stability Theorems Concrete Review Faces HalfTest Threshold EqualityCore Universal TestLower ReviewPlus; do
  printf 'CHECK %s\n' "$n"
  lean -DwarningAsError=true -o "$n.olean" "$n.lean"
done
