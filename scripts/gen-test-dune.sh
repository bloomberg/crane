#!/usr/bin/env bash
# Print the dune rules of one test: compile its driver with the extracted C++
# and run it.  The rules live in the test's own directory (tests/<folder>/<name>/dune).
# Usage: ./scripts/gen-test-dune.sh tests/<folder>/<name>

for dir in "${@%/}"; do
    dir="$dir/"
    name=$(basename "$dir")
    # Find all .v files
    vfiles=($(ls "$dir"*.v 2>/dev/null | sort))
    vfile=$(basename "${vfiles[0]}" 2>/dev/null)

    if [ -f "$dir$name.t.cpp" ] && [ -n "$vfile" ]; then
        # Check if this is a BDE test (name ends with _bde) or GMP test (name ends with _gmp)
        if [[ "$name" == *_bde ]]; then
            compile_script="compile-bde.sh"
        elif [[ "$name" == *_gmp ]]; then
            compile_script="compile-gmp.sh"
        else
            compile_script="compile-std.sh"
        fi
        # Separate Extraction generates .cpp named after the .v file (PascalCase),
        # not the directory name (snake_case).
        # Check ALL .v files for Separate Extraction.
        sep_ext_vfiles=()
        for vf in "${vfiles[@]}"; do
            if grep -q "Crane Separate Extraction" "$vf" 2>/dev/null; then
                sep_ext_vfiles+=("$vf")
            fi
        done
        if [ ${#sep_ext_vfiles[@]} -gt 0 ]; then
            # One .cpp per separate-extraction .v file
            cppsrcs=""
            for vf in "${sep_ext_vfiles[@]}"; do
                base=$(basename "${vf%.v}")
                cppsrcs="$cppsrcs ${base}.cpp"
            done
            cppsrcs=$(echo $cppsrcs)
        else
            # One `Crane Extraction "target"` command produces one target.cpp.
            # A directory may hold several -- a library unit and the unit that
            # consumes it -- and all of them have to be compiled and linked.
            # Commands wrapped in `Fail` (rejection regressions) produce
            # nothing, and the anchored pattern skips them.
            cppsrcs=""
            for vf in "${vfiles[@]}"; do
                targets=$(grep -hoE '^[[:space:]]*Crane([[:space:]]+[A-Za-z]+)*[[:space:]]+Extraction[[:space:]]+"[^"]+"' "$vf" 2>/dev/null \
                          | sed -E 's/.*"([^"]+)"$/\1/')
                for t in $targets; do
                    # A target written into a subdirectory is not part of this
                    # test's binary, and one with its own .t.cpp is a separate
                    # test sharing the directory -- linking it in would bring a
                    # second main().
                    case "$t" in */*) continue ;; esac
                    if [ "$t" != "$name" ] && [ -f "$dir$t.t.cpp" ]; then
                        continue
                    fi
                    case " $cppsrcs " in
                        *" $t.cpp "*) ;;
                        *) cppsrcs="$cppsrcs $t.cpp" ;;
                    esac
                done
            done
            cppsrcs=$(echo $cppsrcs)
        fi
        # The driver is linked first, so its translation unit is initialised
        # first: a header's variable must then hold its value before a
        # generated .cpp's initialisation has run -- the order that shows an
        # initialisation-order bug, which the other order hides.
        srcs=$(echo $name.t.cpp $cppsrcs)
        # What extraction writes: each compiled .cpp and its header, moved out
        # of the build's extraction directory and promoted into this directory.
        generated=$(for c in $cppsrcs; do echo "${c%.cpp}.cpp ${c%.cpp}.h"; done | tr ' ' '\n' | LC_ALL=C sort | tr '\n' ' ')
        generated=$(echo $generated)
        allvos=$(for vf in "${vfiles[@]}"; do b=$(basename "${vf%.v}"); echo "$b.vo"; done | LC_ALL=C sort | tr '\n' ' ')
        allvos=$(echo $allvos)
        if [ -n "$generated" ]; then
            cat << EOF
(rule
 (alias extracted)
 (mode promote)
 (targets $generated)
 (deps $allvos
  %{project_root}/scripts/collect-extracted.sh)
 (action
  (run %{project_root}/scripts/collect-extracted.sh %{project_root} $generated)))
EOF
        fi
            cat << EOF
(rule
 (targets $name.t.exe)
 (deps $name.t.cpp${generated:+ $generated} (source_tree .)
  (source_tree %{project_root}/theories/cpp) (source_tree %{project_root}/theories/cpp_bde) %{project_root}/scripts/$compile_script)
 (action
  (run %{project_root}/scripts/$compile_script %{project_root} $name.t.exe $srcs)))
(rule
 (alias runtest)
 (deps $name.t.exe)
 (action (run ./$name.t.exe)))
(rule
 (alias runtest)
 (deps $allvos)
 (action (progn)))
EOF
    fi
done
