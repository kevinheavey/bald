# Check recorded Gentoo debug restrictions offline

Run `effective_restrictions.py` from a trusted Bald checkout with Python 3.11+.
Capture JSON, reviewed recipes and the optional base tar use the standard library.
Install PyArrow 17+ ahead of time for the Parquet options. The CLI reads local
files only. It never runs Portage, evaluates ebuilds or saved environments,
downloads data or issues approvals.

## Private captures

Use immutable, completed snapshots. Keep all inputs and reports outside Git
and public staging. Set `work` to a private directory. From the checkout
root, run the following for the two example CPVs.

```sh
umask 077
tool=scripts/gentoo-corpus/debug/effective_restrictions.py
python3 -B "$tool" --captures "$work/recaptured" \
  --cpv app-admin/fetchlog-1.6 --cpv app-admin/genromfs-0.5.7 \
  --out "$work/terms.json"
```

Repeat `--cpv` for exact category/package-version strings, including revisions.
For fetchlog the tool reads these two files under `$work/recaptured`.

* `app-admin__fetchlog-1.6/effective.json` holds the target's flat compile-phase
  LICENSE, USE and RESTRICT from capture.sh.
* `app-admin__fetchlog-1.6/records/installed.json` is [collect.py](../collect.py)
  output. Its `target` must match. The tool reads the `packages` array by exact
  `cpv`, including a separate installed target row if present. A previous
  installation can differ from a fresh compile.

By default the installed selection includes every CPV in `input_owners`,
including paths from probes. Add `--owner CATEGORY/PF` for each independently
identified extra CPV to check in every snapshot, or `--all-installed` for
the entire package database. The tool never assigns ownership. For example,
the pilot lists Portage and gcc-config for generated files. After independently
checking those assignments, include `--owner sys-apps/portage-3.0.83-r1`
and `--owner sys-devel/gcc-config-2.12.2` if needed.

For other campaigns compare the same selection with the arrays produced by
[metadata review](review-metadata.md). Use the SHA-256s from an independent
review record. Either option works separately.

```sh
python3 -B "$tool" --captures "$work/recaptured" --cpv "$cpv" \
  --recipes "$target_sha256" "$work/reviewed/recipes.json" \
  --base-recipes "$base_sha256" "$work/reviewed/base-recipes.json" \
  --out "$work/compare.json"
```

## Reading the report

Without `--out` the JSON goes to stdout. File output requires a new path
and uses mode 0600. Keep the report private. Check the exit status.

* **0** means the requested observations are present and consistent. This
  can include nonempty RESTRICT, even `bindist`.
* **1** writes a report with gaps or differences. Inspect every `issues`
  entry and the observations under `packages[cpv]`.
* **2** indicates invalid input, an integrity or I/O failure, or a usage
  error. Discard any partial output.

Each observation gives a logical source name and the exact recorded strings.
JSON pointers and Parquet row numbers are zero-based. `sha256` hashes the
original file bytes and `pins` identifies the public references. Capture
rows name the target snapshot. `in_input_owners` records whether collect.py
listed the installed CPV. License-only indexes contribute only LICENSE.

An absent key appears in `missing` with JSON null in `values`. An explicit
`""` stays in `values` and appears in `empty`. Input nulls, non-strings,
duplicate keys and duplicate package rows are invalid. Empty LICENSE and
whitespace-only values are findings. Empty USE and RESTRICT are valid
observations. Nothing fills missing fields. Comparisons across builds and
files use literal strings, preserving conditions, repeated tokens, alternatives
and order. Investigate differences even when a different build explains them.

This checks recorded metadata only. It cannot attest that a capture is
authentic or complete, prove identical package builds, interpret license
grants or authorize redistribution. Independently verify missing restrictions
and follow [ownership](review-owners.md) and [notice](review-notices.md) review.

## Pinned references and tests

Set `fixture` to the local metadata directory described below. The following
options work independently with private captures. With
`--public-part` alone the tool examines the public rows for both targets
and all four base CPVs. It does not reconstruct private captures.

* `--public-part "$fixture/pilot"` uses [the public pilot](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/tree/74401795299e7be1654b8dd0f72a8b41ab0f639e/gentoo-debug/recovery-20261230/w001/part-01).
  Copy SHA256SUMS, provenance.json, recipes.json, base-recipes.json,
  packages.parquet, licenses.parquet and sources.parquet into that directory.
  The manifest itself is pinned. The tool checks every consumed file.
* `--sources "$fixture/sources"` uses configurations.parquet and sources.parquet
  from [the source dataset](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus-sources/tree/d816a027f196fc4fa25e17e3fa50815deac0e394).
  The archive index contributes license expressions. `configurations` lists
  alternative source selections. Each observed USE set must match one for
  that CPV. A match says nothing about the active RESTRICT or ebuild identity.
* `--release-packages "$fixture/release/packages.parquet"` uses the
  [root full-build index](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/resolve/74401795299e7be1654b8dd0f72a8b41ab0f639e/packages.parquet).
  Its empty strings are marked `possibly_defaulted` because the exporter
  can write them for absent fields. It lacks a target row for Portage 3.0.83-r1.
* `--base-tar "$fixture/base.tar"` checks selected installed CPVs against the
  [pinned runtime](retry-plan.md). Supply the verified, uncompressed tar.
  The tool hashes it, reads only the named VDB fields in memory and strips
  outer whitespace like collect.py. An absent member stays missing.

```sh
python3 -B "$tool" --public-part "$fixture/pilot" --sources "$fixture/sources"
```

Expect **exit 1** for the public example. Fetchlog and genromfs record
empty RESTRICT. All four base recipes omit it. The optional runtime
comparison observes `test` for GCC, glibc and Portage and a missing VDB
member for gcc-config.

The standalone tests use small temporary fixtures. Set `RESTRICTIONS_FIXTURE`
for the pilot, source and root indexes above. Set `RESTRICTIONS_BASE` as
well for the larger runtime checks, including a genuine USE difference.
The full-build iputils-20250605-r4 enables filecaps. The base omits it.

```sh
tests=scripts/gentoo-corpus/debug/test_effective_restrictions.py
python3 -B "$tests"
RESTRICTIONS_FIXTURE="$fixture" RESTRICTIONS_BASE="$fixture/base.tar" python3 -B "$tests"
```
