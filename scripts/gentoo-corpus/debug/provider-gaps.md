# Rank Gentoo debug provider gaps offline

Run `provider_gaps.py` on a fixed private copy of one batch. It reads local
files and prints JSON. It never runs Portage, pkg-config, a build, a captured
program or a command from a log. Keep the batch and the report outside Git.
The report includes target CPVs, even for attempts without usable evidence.

## Dry run

Use Python 3.11+ on Linux. With PyArrow already available, point `--packages`
at the **root** packages.parquet from
`kheavey/gentoo-linker-corpus@74401795299e7be1654b8dd0f72a8b41ab0f639e`.
Its SHA-256 is `5a1cf236ec31604aab5a8f4d89249a40b5620f6223e36fd30e1b3c2541c05c51`.
The public pilot `gentoo-debug/recovery-20261230/w001/part-01` pins that file,
Gentoo tree `57dec8dc002a965c647f8d7acd4ffb459e7a31fc` and
`kheavey/gentoo-linker-corpus-sources@d816a027f196fc4fa25e17e3fa50815deac0e394`.
Use those recipes for manual review. The CLI needs no archives or source checkout.

From the Bald root, with the inputs under `$HOME/private/gentoo`, run

```sh
umask 077
d=scripts/gentoo-corpus/debug
w="$HOME/private/gentoo"
python3 -B "$d/provider_gaps.py" "$w/recaptured" --packages "$w/packages.parquet" \
    --installed "$w/installed.json" > "$w/provider-gaps.json"
python3 -B "$d/test_provider_gaps.py"
PROVIDER_GAPS_PACKAGES="$w/packages.parquet" python3 -B "$d/test_provider_gaps.py"
```

Each immediate `category__PF/build.log` represents one attempt, for example
`app-admin__clsync-0.4.5/build.log`. Keep repeated attempts in separate batches.
Use the [collector](../collect.py) shape for installed.json, for example
`{"target":"app-admin/clsync-0.4.5","packages":[{"cpv":"dev-util/pkgconf-3.0.7"}]}`.
Supply the complete VDB, even when a build failed before collection.

* An attempt's `records/installed.json`, `raw/records/installed.json` or
  `installed.json` takes precedence. Supply only one. A recorded target must match.
* Omit `--installed` unless the specified inventory applies to **every** attempt
  without its own file. Passing it explicitly treats that VDB as shared, even
  when collected for another target. A missing inventory never means an empty root.
* The optional compile exit in `status` or `raw/status` takes precedence on
  success. Zero rules out a missing compile provider even if collection failed.
  Without a status, use one failed attempt per log. Incomplete logs, interleaved
  builds and unmarked optional checks can still mislead the parser.
  It recognizes English pkgconf, Autoconf, FindPkgConfig, Meson, shell and
  compiler diagnostics. It ignores known probes, version conflicts and
  errors after a completed compile.

Exit 0 means the report is complete, including when `ranked` is empty.
Exit 2 indicates invalid input, an unavailable reader or a failed pin check.
Supply local regular files without symlinks. Do not modify them during analysis.

## Reading the report

* `ranked` counts **distinct targets** with a diagnostic, a unique matching
  provider in that target's release snapshot and no installed provider.
  Repeated lines and aliases count once. Each row keeps one exact CPV, sorted
  USE set, SLOT, BINPKGMD5 and BUILD_TIME. Ties use that order. Check these
  fields before sharing a binary. The printed command only pins the CPV.
* `shared` groups repeated module, header and tool names across targets, including
  inconclusive cases. One-based lines point back to the private logs.
  Unknown tokens group by equality but their names are withheld.
* `targets` records the inventory source, compile status, release snapshot state,
  total absent CPVs excluding self, and diagnostic evidence. `dependencies`
  is a flat installed snapshot. The difference includes incidental packages.
  Only explicit missing commands count as `build_tool`. A pkg-config
  `required by` other than `virtual:world` identifies a `transitive` module.
  Header and ordinary module diagnostics cannot prove a direct ebuild dependency.
* The reviewed names distinguish `X11/Xatom.h` (xorg-proto) from
  `X11/Xlib.h` (libX11), `aclocal` (automake-wrapper) from `aclocal-1.19`
  (automake), and slot-specific GTK and Guile modules. An installed provider
  of unknown slot can block a suggestion. A known different slot can coexist.
  A few feature checks, such as `X` for `cairo-xlib`, give `use_disabled`
  if the pinned variant lacks the required flag.
* Generic headers, compound requirements and multiple matches can be ambiguous.
  Check the actual include path, tool PATH, PKG_CONFIG_PATH, slots, USE and
  the target's BDEPEND and DEPEND. An installed CPV may have `different_fields`.
  Failed builds with resolved, complete VDBs still supply candidates.
  Missing or incomplete snapshots and unknown names give no recommendation.

For example, a missing GLib candidate can print this **unevaluated** dry run
for a separately prepared offline Gentoo root with a local binary index.

```sh
emerge --pretend --verbose --oneshot --usepkgonly --getbinpkg=n --autounmask=n '=dev-libs/glib-2.88.4-r1'
```

The mappings are finite hints. They cannot establish file ownership in your
root, binary availability, compatible variants, build order, a successful
retry or publication eligibility.

## Standard-library alternative

A coordinator with PyArrow can prepare this exact export once from the same
local release. Keep row order and the original JSON string in `dependencies`.
The CLI verifies SHA-256 over the uncompressed lines before reading records.

```sh
python3 -B - "$w" <<'PY'
import gzip, hashlib, json, pathlib, sys
import pyarrow.parquet as pq
root = pathlib.Path(sys.argv[1])
columns = ["cpv", "tree_commit", "deps_exit", "build_ok", "dependencies"]
with (root / "packages.parquet").open("rb") as f:
    if hashlib.file_digest(f, "sha256").hexdigest() != "5a1cf236ec31604aab5a8f4d89249a40b5620f6223e36fd30e1b3c2541c05c51":
        raise SystemExit("wrong release")
    f.seek(0)
    with gzip.open(root / "packages.jsonl.gz", "xb", compresslevel=1) as out:
        for batch in pq.ParquetFile(f).iter_batches(batch_size=64, columns=columns):
            for row in batch.to_pylist():
                out.write((json.dumps([row[k] for k in columns]) + "\n").encode())
PY
python3 -B "$d/provider_gaps.py" "$w/recaptured" --packages "$w/packages.jsonl.gz" \
    --installed "$w/installed.json" > "$w/provider-gaps.json"
PROVIDER_GAPS_PACKAGES="$w/packages.jsonl.gz" python3 -B "$d/test_provider_gaps.py"
```

The optional pinned test uses synthetic failures and real release dependencies.
It expects three GLib targets, two each for libX11 and SuiteSparse_config and one
for dos2unix. The public pilot contains successful fetchlog and genromfs
captures and supplies no private failure logs.
