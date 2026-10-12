#!/bin/bash
set -euo pipefail
export BALD_CACHE=0
binary=$1
workload=$2
output=/workspace/bench-cloud/host-tuning/perf-output
if [ "$workload" = chain ]; then
 arguments=(-e _start /workspace/reference/bench/mid9/*.o)
else
 arguments=(-e _start /workspace/reference/bench/archive-density/main100.o /workspace/reference/bench/archive-density/libmembers.a)
fi
for ((iteration=0; iteration<600; iteration++)); do
 "$binary" --no-fork --threads=1 "${arguments[@]}" -o "$output"
 rm -f "$output"
done
