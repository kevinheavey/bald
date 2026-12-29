# Audit Gentoo case IDs

Run from the checkout with Python 3.11+, PyArrow 17+ and zstandard, or use
the script's uv metadata. Use immutable local inputs. Reports include local
source paths, so keep them private and outside Git.

```sh
tool=scripts/gentoo-corpus/debug/case_duplicates.py
rev=74401795299e7be1654b8dd0f72a8b41ab0f639e
root=/tmp/gentoo-index/kheavey/gentoo-linker-corpus/$rev
pilot=$root/gentoo-debug/recovery-20261230/w001/part-01
python3 "$tool" --index "$pilot/invocations.parquet"
python3 "$tool" --public-root "$root" --capture /captures/a --capture /captures/b > /tmp/audit.json
python3 scripts/gentoo-corpus/debug/test_case_duplicates.py
```

For the complete public comparison use the cache layout from
[inventory](inventory-coverage.md) with the revision above. Only the root
invocations.parquet and all 399 gentoo-debug invocation indexes are needed.
The auditor verifies the release SHA-256 and the combined SHA-256 of sorted
`<lowercase file SHA-256>  <relative POSIX path>\n` lines from the pinned
debug tree. Missing, extra or changed invocation indexes fail verification.
Individual `--index` files are unverified. No download, source archives,
linker execution or object packs are needed for the audit.

Each repeated `--capture` names one raw JSON file or a directory searched
recursively for links-*/*.json, including probes. Pass each capture separately
to distinguish within-capture repeats from cross-capture repeats. Each
Parquet file counts as one source. Locations are relative filenames or
one-based row numbers. Overlapping input files are rejected.

The auditor calls build-dataset.py's case_id on the original record or
published metadata. Each row participates once under each distinct ID it
carries, computed and published. A publication can omit original inputs,
so a mismatch alone is informational. A pair may appear under two IDs.
Counts of classifications are counts of duplicate IDs. Both within and
across can hold for the same group.

* `exact_replay` means equal ordered command, cwd, replay environment and
  sorted file metadata including SHA-256, path, response role, real path
  and symlink chain. Input multiplicity matters.
* `normalized_replay` permits GCC temporary names to change, preserving
  argument order, repeated uses and the mapping to input digests. Names
  absent from arguments and symlink details remain literal.
* `differing_inputs` means a command or input fingerprint differs after
  this normalization. Inspect every occurrence before selecting a case.
  No winner is selected and no ID is rewritten.

Exit 0 indicates no differing inputs, 1 indicates a conflict and 2 indicates
invalid or incomplete input, including missing file hashes. Exit status and
output digest differences are listed independently. Replay labels describe
recorded input equivalence only. The audit cannot verify payload bytes,
unrecorded environment or actual linker determinism.
