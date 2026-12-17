#!/bin/sh
set -eu
unset PYTHONOPTIMIZE
if grep -En '(^|[^A-Za-z0-9_])(sorry|admit|axiom|native_decide|unsafe)([^A-Za-z0-9_]|$)' "$(dirname "$0")"/lean/*.lean; then exit 1; fi
root=$(CDPATH='' cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
cp -R "$root/lean" "$root/tests" "$out/"
cd "$out/lean"
find . -type f \( -name "*.olean" -o -name "*.ilean" \) -delete
sh verify.sh > trace 2>&1 || { cat trace; exit 1; }
cat trace
if grep -Eq 'sorryAx|error:' trace; then exit 1; fi
cd "$out/tests"
python3 -B trees.py
python3 -B comparison.py
python3 -B separation.py
python3 -B criterion.py
python3 -B witness.py
if [ "${1:-}" = full ]; then
 python3 -B hunt.py > search
 cat search
 test "$(cat search)" = "$(printf '6 82\n7 308')"
fi
echo 'CORE PASS'
