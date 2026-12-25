#!/usr/bin/env bash
# Show which translations change with a new build of the Aeneas fork:
#   scripts/compare-aeneas.sh OLD_AENEAS NEW_FORK DIRECTORY
# OLD_AENEAS is the binary of the old build, NEW_FORK the checkout of the new one, at the pin. DIRECTORY must not exist.
# Then pass DIRECTORY/fork to any check in place of the fork. It uses the new build, also runs the old one, and adds a
# line for each Lean file to DIRECTORY/result: `same FILE` or `DIFF FILE`, with both versions in DIRECTORY.
set -euo pipefail

if [[ ${BALD_COMPARE_AENEAS:-} == run ]]; then
    dir=$1 old=$2 new=$3
    shift 3
    status=0
    "$new" "$@" || status=$?
    args=("$@") at=
    dest=.
    for ((i = 0; i + 1 < ${#args[@]}; i++)); do
        [[ ${args[i]} != -dest ]] || { at=$((i + 1)); dest=${args[at]}; }
    done
    run=$(mktemp -d "$dir/run.XXXXXX")
    mkdir "$run/old" "$run/new"
    if [[ -n $at ]]; then args[at]=$run/old; else args+=(-dest "$run/old"); fi
    old_status=0
    "$old" "${args[@]}" >"$run/log" 2>&1 || old_status=$?
    result=
    ((status == old_status)) || result+="DIFF exit status $old_status, now $status: ${run##*/}"$'\n'
    while IFS= read -r file; do
        if cmp -s "$run/old/$file" "$dest/$file"; then
            result+="same $file"$'\n'
            rm "$run/old/$file"
        else
            result+="DIFF $file: ${run##*/}"$'\n'
            [[ ! -e $dest/$file ]] || install -D "$dest/$file" "$run/new/$file"
        fi
    done < <(cd "$run/old" && find . -name '*.lean' -printf '%P\n')
    # One write for each run, because checks translate several crates at once
    printf '%s' "$result" >>"$dir/result"
    exit "$status"
fi

(($# == 3)) || { sed -n '2,6s/^# //p' "$0" >&2; exit 2; }
old=$(realpath -e "$1") fork=$(realpath -e "$2") script=$(realpath -e "$0")
new=$(realpath -e "$fork/bin/aeneas")
mkdir "$3"
dir=$(realpath -e "$3")
mkdir -p "$dir/fork/bin"
find "$fork" -mindepth 1 -maxdepth 1 ! -name bin -exec ln -s -t "$dir/fork" {} +
{
    echo '#!/usr/bin/env bash'
    printf 'BALD_COMPARE_AENEAS=run exec %q %q %q %q "$@"\n' "$script" "$dir" "$old" "$new"
} >"$dir/fork/bin/aeneas"
chmod +x "$dir/fork/bin/aeneas"
: >"$dir/result"
echo "Pass $dir/fork to the checks and then read $dir/result"
