# Capture compile-phase distfiles

From the checkout, generate a standalone replacement for the pilot's
`build/capture.sh` in a private staging directory outside Git.

```sh
python3 scripts/gentoo-corpus/debug/capture_archives.py --out "$work/capture.sh"
bash -n "$work/capture.sh"
```

Omit `--out` for stdout. The file option requires a new path. Review and
install the generated script as `/seed/capture.sh` alongside the
[pilot helpers](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/tree/74401795299e7be1654b8dd0f72a8b41ab0f639e/gentoo-debug/recovery-20261230/w001/part-01/build).
Use the verified filtered base, tree, pinned collect.py and ld-capture.py,
and flat distfiles from source revision
`d816a027f196fc4fa25e17e3fa50815deac0e394`. Run configure.sh first.
Keep all package execution inside disposable offline workers with no host
mounts or credentials. Prefer a fresh worker per CPV. Never run the
generated script on the host.

```sh
cpv=app-admin/fetchlog-1.6
dest="$work/recaptured/${cpv//\//__}"
mkdir -p "$work/recaptured"
mkdir "$dest" &&
  docker exec "$id" bash -lc 'bash /seed/capture.sh "$1"' bash "$cpv" &&
  docker cp "$id:/corpus/." "$dest/"
```

Use exact entries from /seed/packages. Copy before another invocation.
The wrapper locks the worker during capture, moves any previous /corpus
aside, removes stale target environment evidence and restores bashrc and
make.conf after compile. Discard interrupted workers. The lock does not
cover docker cp or isolate other package writes elsewhere in the worker.

Only the target's compile phase records A. Repeated observations must
agree. The ordered basenames go into effective.json with the final saved
Portage variables. The fetchlog-1.6 MAKEFLAGS override follows the pilot.
The parser accepts simple literal scalar declarations and never executes
the saved environment. Missing or empty A, missing cached files, unsupported
flag quoting and failed builds are errors. Require wrapper exit zero even
when status (the compile result) is zero. Retain raw archives, build.ns,
status, records and store privately. Check actual compiler producers and
GNU replay with [check_capture.py](check_capture.md) and verify archive
hashes and licenses during [metadata review](review-metadata.md).

Run `python3 -B scripts/gentoo-corpus/debug/test_capture_archives.py`
on merged-/usr amd64 Linux with Python 3, Bash and unprivileged bubblewrap.
The tests use stub seed helpers in fresh temporary roots.
