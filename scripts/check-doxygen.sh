#!/bin/bash
# Run Doxygen (tests/Doxyfile) over every generated public header and fail on
# any warning: the comments Crane writes must be well-formed Doxygen.  Each
# test's headers are a project of their own, as a consumer would document
# them: two tests declaring the same name are not one entity.
#
# Usage: scripts/check-doxygen.sh [suite-dir ...]
#   (default: tests/basics tests/monadic tests/regression)
#
# Prints the warnings of each failing test and exits nonzero if there was one.

set -u
PROJECT_ROOT="$(cd "$(dirname "$0")/.." && pwd -P)"
export DOXYFILE="$PROJECT_ROOT/tests/Doxyfile"
JOBS="${JOBS:-8}"

if ! command -v doxygen >/dev/null 2>&1; then
    echo "check-doxygen: doxygen not found (brew install doxygen)" >&2
    exit 2
fi

if [ $# -eq 0 ]; then
    set -- "$PROJECT_ROOT/tests/basics" "$PROJECT_ROOT/tests/monadic" \
           "$PROJECT_ROOT/tests/regression"
fi

export SCRATCH
SCRATCH="$(mktemp -d "${TMPDIR:-/tmp}/crane-doxygen.XXXXXX")"
trap 'rm -rf "$SCRATCH"' EXIT

# Document one test directory's generated headers; print its warnings if
# Doxygen had any.  A generated header is one Crane wrote: it opens with
# [#pragma once] and has the implementation file Crane writes beside it, as
# check-headers decides.
document() {
    local dir="$1" name headers=()
    name="$(basename "$dir")"
    for h in "$dir"/*.h; do
        [ -f "$h" ] && [ -f "${h%.h}.cpp" ] && head -1 "$h" | grep -qx '#pragma once' \
            && headers+=("$h")
    done
    [ ${#headers[@]} -eq 0 ] && return 0
    mkdir -p "$SCRATCH/$name"
    if ! CRANE_DOXYGEN_INPUT="${headers[*]}" CRANE_DOXYGEN_OUTPUT="$SCRATCH/$name" \
            doxygen "$DOXYFILE" > "$SCRATCH/$name.log" 2>&1; then
        echo "== $name"
        cat "$SCRATCH/$name.log"
    fi
    rm -rf "${SCRATCH:?}/$name"
}
export -f document

failures="$(for suite in "$@"; do
    for dir in "$suite"/*/; do printf '%s\0' "${dir%/}"; done
done | xargs -0 -n 1 -P "$JOBS" bash -c 'document "$0"')"

if [ -n "$failures" ]; then
    echo "$failures"
    echo "check-doxygen: $(grep -c '^== ' <<< "$failures") test(s) with Doxygen warnings"
    exit 1
fi
echo "check-doxygen: no warnings"
