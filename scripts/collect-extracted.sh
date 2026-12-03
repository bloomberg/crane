#!/usr/bin/env bash
# collect-extracted.sh <project-root> <file>...: move the files extraction
# wrote for this test out of the build's extraction directory into the
# current directory, where they are the targets of the rule running this.
#
# A test's theory writes its extracted C++ into <build>/.extracted (its
# -output-directory), which dune does not manage; moving the files rather
# than copying them means a .vo dune restored from its cache without running
# extraction leaves nothing here, and the build stops instead of compiling
# files an earlier extraction wrote.
set -euo pipefail
build="$(cd "$1/.." && pwd -P)"
shift
here="$(pwd -P)"
rel="${here#"$build"/default/}"
for f in "$@"; do
    src="$build/.extracted/$rel/$f"
    if [ ! -f "$src" ]; then
        echo "collect-extracted: $rel/$f was not extracted by this build" >&2
        echo "  (a .vo restored from dune's cache does not extract: rebuild with DUNE_CACHE=disabled)" >&2
        exit 1
    fi
    mv -f "$src" "$f"
done
