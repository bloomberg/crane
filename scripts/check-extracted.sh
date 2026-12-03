#!/usr/bin/env bash
# check-extracted.sh [build-dir]: fail if a file extraction wrote is still in
# the build's extraction directory, i.e. no test's collect rule (alias
# extracted, scripts/collect-extracted.sh) names it as a target, so its
# committed copy would not be updated and nothing would compile it.  Run after
# building @tests/extracted.
set -euo pipefail
build="${1:-_build}"
[ -d "$build/.extracted" ] || exit 0
left=$(cd "$build/.extracted" && find . -type f | sed 's|^\./||' | LC_ALL=C sort)
if [ -n "$left" ]; then
    echo "extracted but collected by no test's rules (add them to the targets of the" >&2
    echo "test's (alias extracted) rule in its dune file):" >&2
    printf '  %s\n' $left >&2
    exit 1
fi
