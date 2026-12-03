#!/usr/bin/env bash
# Each test directory tests/<folder>/<name>/ holding <name>.t.cpp carries its
# own dune file with the rules that compile and run it (scripts/gen-test-dune.sh).
#
# Usage: ./scripts/check-dune-rules.sh [--check | --diff | --regenerate <test-dir>...]
#
#   (no option)    write the rules of every test that has none
#   --check        write nothing; fail if a test has no rules
#   --diff         list the tests whose rules differ from the generated ones
#                  (hand edits, such as an extra .vo or .cpp, are allowed)
#   --regenerate   overwrite the named tests' rules with the generated ones

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
PROJECT_ROOT="$(dirname "$SCRIPT_DIR")"
cd "$PROJECT_ROOT"

mode=write
case "${1:-}" in
    --check) mode=check ;;
    --diff) mode=diff ;;
    --regenerate)
        shift
        for d in "$@"; do
            d=${d%/}
            [ -f "$d/$(basename "$d").t.cpp" ] || { echo "not a test directory: $d" >&2; exit 1; }
            "$SCRIPT_DIR/gen-test-dune.sh" "$d" > "$d/dune"
            echo "regenerated $d/dune"
        done
        exit 0 ;;
    "") ;;
    *) echo "usage: $0 [--check | --diff | --regenerate <test-dir>...]" >&2; exit 2 ;;
esac

missing=0
differ=()
for folder in basics monadic regression wip; do
    for d in tests/$folder/*/; do
        d=${d%/}
        name=${d##*/}
        [ -f "$d/$name.t.cpp" ] || continue
        # A name is written into dune syntax and shell commands unquoted.
        if [[ ! "$name" =~ ^[A-Za-z0-9_]+$ ]]; then
            echo "unsafe test name, skipped: $d" >&2
            missing=$((missing + 1))
            continue
        fi
        if [ ! -f "$d/dune" ]; then
            missing=$((missing + 1))
            # A directory with no .v of its own (a harness) gets no rules.
            rules=$("$SCRIPT_DIR/gen-test-dune.sh" "$d")
            if [ -z "$rules" ]; then
                missing=$((missing - 1))
            elif [ "$mode" = write ]; then
                printf '%s\n' "$rules" > "$d/dune"
                echo "added $d/dune"
            else
                echo "no rules: $d" >&2
            fi
        elif [ "$mode" = diff ] && ! cmp -s <("$SCRIPT_DIR/gen-test-dune.sh" "$d") "$d/dune"; then
            differ+=("$d")
        fi
    done
done

if [ "$mode" = diff ]; then
    printf '%s\n' "${differ[@]+"${differ[@]}"}"
fi
[ "$mode" = check ] && [ "$missing" -gt 0 ] && exit 1
exit 0
