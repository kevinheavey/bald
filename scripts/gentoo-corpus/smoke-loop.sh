#!/bin/sh
# Smoke-check packages as a build run finishes them.
# Usage: smoke-loop.sh RESULTS LINKER [WORKERS]
here=$(dirname "$0")
while :; do
	"$here/smoke-check.py" --results "$1" --linker "$2" --workers "${3:-4}"
	sleep 900
done
