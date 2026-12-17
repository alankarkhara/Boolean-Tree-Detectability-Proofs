#!/bin/sh
set -eu
export LEAN_PATH=.
lean --version
lean -o Lower.olean Lower.lean
lean -o Bridge.olean Bridge.lean
lean -o Upper.olean Upper.lean
lean -o Mixed.olean Mixed.lean
lean -o Gap.olean Gap.lean
lean -o Fork.olean Fork.lean
lean -o Cover.olean Cover.lean
lean -o Narrow.olean Narrow.lean
lean -o Universal.olean Universal.lean
lean -o Finite.olean Finite.lean
status=0
for m in StuckOptimal ClaimCoverage Lifting SmallArity Repeated FourCube Examples Rename CubeBits SuiteMasks CubeRivals FourNormalize FiniteMinimum MinimumChecked WitnessExact Cost Counts MixedCounts ExtraClaims SuiteCounts; do
  lean -o "$m.olean" "$m.lean" || status=1
done
exit "$status"
