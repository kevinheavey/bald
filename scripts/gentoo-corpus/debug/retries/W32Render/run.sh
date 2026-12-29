#!/bin/bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=$(realpath "$1")
image=$(cat "$work/image")
[[ $image =~ ^sha256:[a-f0-9]{64}$ ]]
failed=0
matched=0
while read -r digest path; do
    cpv=${path%/recipe.json}
    if [[ $# -gt 1 && $cpv != "$2" ]]; then continue; fi
    matched=1
    echo "$cpv"
    log="$work/${cpv#*/}.log"
    if tar -cf - -C "$here" build.sh flags.awk -C "$work/bundles/$cpv" . |
        docker --config "$work/docker" run --rm -i --pull never --network none \
            --cap-drop ALL --security-opt no-new-privileges --pids-limit 512 \
            --user 65534:65534 -e HOME=/var/tmp -e TMPDIR=/var/tmp -w /var/tmp "$image" \
            bash -ec 'mkdir job; cd job; tar -xf -; bash build.sh' >"$log" 2>&1; then
        tail -4 "$log"
    else
        tail -15 "$log"
        failed=1
    fi
done < "$here/recipes.sha256"
((matched)) || exit 2
exit "$failed"
