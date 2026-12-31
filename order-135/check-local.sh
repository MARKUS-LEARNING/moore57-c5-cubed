#!/bin/sh
# Standalone checks with the pinned Lean toolchain, without Mathlib.
set -eu
cd "$(dirname "$0")/../lean"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
mkdir -p "$out/Moore135"
export LEAN_PATH="$out"
for name in FixedCycles OrbitDegree Reduction; do
    lean -DwarningAsError=true -o "$out/Moore135/$name.olean" "Moore135/$name.lean"
done
cat > "$out/Audit.lean" <<'LEAN'
import Moore135.FixedCycles
import Moore135.Reduction
#print axioms Moore57.OrbitDegree.fixed_on_cycles
#print axioms Moore57.OrbitDegree.exterior_free
#print axioms Moore57.OrbitDegree.mixed_free
#print axioms Moore57.OrbitDegree.partition
#print axioms Moore57.OrbitDegree.global_reduction
#print axioms Moore57.OrbitDegree.pair_bound
LEAN
lean "$out/Audit.lean"
