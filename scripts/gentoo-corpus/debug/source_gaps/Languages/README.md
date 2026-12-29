# Recover the language source gap

Use Python 3.11+, PyArrow and curl from the repository root. Choose a trusted
cache and a new stage outside Git. Allow about 4 GiB for both.

```sh
d=scripts/gentoo-corpus/debug/source_gaps/Languages
python3 -B "$d/test_languages.py"
python3 -B "$d/resolve.py" --cache /tmp/lang-cache --out /tmp/lang-stage
```

At kheavey/gentoo-linker-corpus revision
74401795299e7be1654b8dd0f72a8b41ab0f639e, start with distinct root invocation
CPVs. Subtract successful debug packages (build_ok, zero bfd_exit, positive
cases) across 399 package tables, then exact CPVs in sources.parquet at
kheavey/gentoo-linker-corpus-sources revision
d816a027f196fc4fa25e17e3fa50815deac0e394.

| Category | Invoked | Debug | Additional exact | Gap |
| --- | ---: | ---: | ---: | ---: |
| dev-lang | 92 | 33 | 25 | 34 |
| dev-ruby | 96 | 78 | 6 | 12 |
| dev-go | 11 | 0 | 1 | 10 |

The resolver pins the combined debug paths and digests and reuses the
Haskell resolver's unchanged index and snapshot hashes. Selection was
reviewed against Gentoo 57dec8dc002a965c647f8d7acd4ffb459e7a31fc and
the release USE sets. Recheck the mapping before changing pins. It covers
Ruby fakegem defaults and overrides, Go dependency archives, amd64 bootstrap
inputs, compiler patches and Grass's literal crate list. Test, signature and
optional Erlang HTML documentation downloads are disabled.

The Libraries helper screens release and literal recipe restrictions before
distfile requests. It tries indexed names then public Gentoo mirrors and
stops on HTTP 401, 403 or 451. Each file must match Manifest size, BLAKE2B
and SHA512 and any matching source index size and SHA256. Cached downloads
are checked again. Remove corrupt entries before retrying. No ebuild runs.

Inspect report.json for staged, partial, missing and restricted results.
Only complete CPVs enter the combined sources.parquet and get their own
tree/, build/distfiles/, recipe.json and sources.parquet. The six columns
and bare archive names follow gentoo-debug/recovery-20261230/w001/part-01.
Exit zero requires complete coverage. Invalid metadata aborts the run.

Configurations reconstruct release inputs with tree-relative recipe paths.
Shared eclasses, profiles and debug overrides remain external. These local
rows establish neither build success nor redistribution rights.
