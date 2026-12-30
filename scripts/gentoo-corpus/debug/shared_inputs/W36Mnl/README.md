# Private libmnl input evidence

This recovers evidence for `net-libs/libmnl-1.0.5` only. The shared input
is the base installation. A separate release build of the same version
installed a different ELF. Neither pilot case used libmnl. The one debug
use found across all 399 public shards is in `g20`.

Keep caches, generated notices, mappings, raw captures, selections and
reports private and outside Git. The tools make no approval, role or
redistribution decisions. No original private captures were available.

## Run from the checkout root

Use a fresh directory, Bash, curl with HTTPS range support, GNU tar,
sha256sum, zstd, readelf and uv. Allow about 800 MB of downloads and
4 GB of working space. The fetch script uses anonymous public URLs.
The extractor works offline. It never sources saved environments, runs
build code or executes the archived binaries.

```bash
set -euo pipefail
umask 077
d=scripts/gentoo-corpus/debug
p=$d/shared_inputs/W36Mnl
work=$(mktemp -d)
uv venv --python 3.13 "$work/env"
py=$work/env/bin/python
uv pip install --python "$py" pyarrow==27.0.0 pyelftools==0.33 zstandard==0.26.0
bash "$p/fetch.sh" "$work/cache"
"$py" -B "$p/extract_mnl.py" "$work/cache" "$work/review"
W36MNL_CACHE="$work/cache" "$py" -B -m unittest discover -s "$p" -p 'test_*mnl.py' -v
```

Keep inputs immutable and use fresh outputs. Discard partial outputs on errors.
The extractor prints the following SHA-256 values. The evidence file
pins the other two. The reports reference the texts under `review/W36Mnl/`.

| Output | SHA-256 |
| --- | --- |
| `base-recipes.json` | `0b6b56af9e11bc0e6329c2cce10e469fade642f905a3404b7d9c645dc2497319` |
| `mapping.json` | `cd92b5f36eb12c2efe58a2391cd86d219b8dc9413c6c447f8d18bc16d9991af9` |
| `evidence.json` | `e9143ffcf734b5ffafa3fd6f041a1d0bb5c77906d455ff70ca459cbde7105d91` |

The [pilot](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/tree/74401795299e7be1654b8dd0f72a8b41ab0f639e/gentoo-debug/recovery-20261230/w001/part-01)
pins release `40f33a94d8b040ddd770db6f50aab95fea256127` and the base.
The extractor runs [validate.py](../../validate.py) on the whole pilot
(two cases, twenty objects, two direct), checks the root indexes at
`74401795299e7be1654b8dd0f72a8b41ab0f639e` against the pinned checksums
and verifies the complete base pack 00004 and its decompressed tar.
It checks only the listed files of `gentoo-debug/wave-20261228/g20`.
For other release packs it authenticates selected ranges including tar
headers and padding, then checks member names, coordinates, zstd payloads,
uncompressed lengths and SHA-256 against `objects.parquet`.
`mapping.json` records the pins and file identities.

## Exact source and notices

The [sources](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus-sources/tree/d816a027f196fc4fa25e17e3fa50815deac0e394)
contain one configuration, one archive and no variant for this CPV.
`distfiles/30/libmnl-1.0.5.tar.bz2` is 314,791 bytes with SHA-256
`274b9b919ef3152bfb3da3a13c950dd60d6e2bcd54230ffeca298d03b40d0525`.
The extractor checks the Gentoo Manifest's sizes, BLAKE2b and SHA-512
for the archive, ebuild and metadata.xml. It compares these package
files and both release eclasses to the repository in the runtime.

* The release GPKG matches Gentoo `57dec8dc002a965c647f8d7acd4ffb459e7a31fc`.
  Its ebuild inherits `verify-sig` and the recorded closure includes
  `eapi9-pipestatus`. The base VDB ebuild differs only in copyright year
  and KEYWORDS. The base records `verify-sig` alone, BUILD_TIME
  `1710327798`, BUILD_ID `1` and no REPO_REVISIONS.
* Both installations have EAPI 8, slot `0/0.2.0`, `-O2 -pipe` and USE
  `abi_x86_64 amd64 elibc_glibc kernel_linux`. Neither `examples` nor
  `verify-sig` is enabled. The saved environments select the tarball
  alone and declare empty RESTRICT. Both lack a separate RESTRICT file.
  The old g20 base recipe is checked against the base VDB. The normalized
  row adds the verified archive size and removes the old count field.
* [Wave 30 part 6](../../pilot/wave30part6/extract_wave30part6.py)
  supplies the 25 member selections for this CPV. Lines 1–8 of
  `src/{callback,nlmsg,socket}.c` credit Pablo Neira Ayuso, 2008–2010.
  `src/attr.c` credits him for 2008–2012. The four headers grant LGPL
  2.1 or later. Preserve the Gentoo expression `LGPL-2.1` verbatim.
  The private owner references the two distinct headers, upstream
  COPYING, README and the separate Gentoo text matching the pilot.
  The two distinct public-domain declarations for 20 example programs
  stay separate under `notices.examples_only`. They do not cover the library.

## Installed role

Both installations have the same six non-directory paths. The installed
header and decompressed README match upstream. The pkg-config file matches
the substituted template. Static builds default off, the ebuild removes
`*.la` and neither appears in the installed inventories. Base CONTENTS
line 6 owns `/usr/lib64/libmnl.so.0.2.0`. Lines 13–14 own `libmnl.so.0`
and `libmnl.so`, each pointing directly to `libmnl.so.0.2.0`.
[owner_paths.py](../../owner_paths.py) checks unique claims and each
literal path through the archived filesystem. MD5 checks CONTENTS
consistency. SHA-256 identifies the actual files.

| Evidence | Bytes | SHA-256 |
| --- | ---: | --- |
| Base and shared input | 26,560 | `fb1906559050a625108acd38de113377fb10934c9fef0be0bfb6febab4d6f6a2` |
| Release target after installation | 21,016 | `0457c59e6ed3fbdab928c7eea61774bceaf4d30e9cd56caba20126deea4d8611` |
| Pre-install output recorded in the link index | 25,672 | `638e663c32023d4fc09ebbc21253a4fea55dd19cf73ef63eba7d47c7a83e38a6` |

Release `runtime.parquet` maps shipped LLD case `1b02308753b7531712a354b8`
to this installed path. The other eight links are configure probes.
The recorded output and target ELF share build ID
`7c701d5ef20966b97108d0ee6a113ec26f5872c5`. No pre-install bytes were
compared. The base ELF lacks a GNU build ID. Both libraries have SONAME
`libmnl.so.0` and require `libc.so.6`. The four direct objects' ELF file
names and definitions agree with `src/Makefile.am` and the captured
version script matches `src/libmnl.map` exactly. Both installations
export all 68 functions at the expected versions (65 at LIBMNL_1.0,
one at 1.1 and two at 1.2).

`shared.cases` records all 126 matching release input occurrences across
23 consumers. Exact paths include `/usr/lib64/libmnl.so` (122),
`/usr/lib/gcc/x86_64-pc-linux-gnu/16/../../../../lib64/libmnl.so` (3)
and `/usr/lib64/libmnl.so.0` (1). The scan checks both owner and digest.
It includes 43 full-build and 83 test-build links, two failures overall,
48 build-internal links, 40 shipped, 37 tests and one configure probe.
The 23 package dependency snapshots agree on SLOT, USE, BUILD_TIME and
BINPKGMD5. They describe full builds. The runtime table lacks a row
for `sci-libs/rocBLAS-10.1.0`.

`consumer_outputs.binaries` joins every shipped case to an installed path
in 20 target GPKGs. The extractor verifies build IDs, CONTENTS and
NEEDED.ELF.2 against each ELF. **39 of 40** have a direct DT_NEEDED for
`libmnl.so.0` and matching versioned imports (721 uses of LIBMNL_1.0 and two of
LIBMNL_1.1). `/usr/sbin/ipset` has
neither. Its companion `libipset.so.13.4.0` has both.

In g20, `sys-apps/ethtool-7.2` GNU ld case `f2ce8fe8936151e7d9c7a525`
opened the verified shared input through the GCC spelling at index 87.
The public role is `build-internal`. The successful release link at
the same normalized path, `1916c4c518ff5f25a02b0e76`, installed
`/usr/sbin/ethtool` with 35 LIBMNL_1.0 imports. Its build ID differs
from the debug link's. The debug role decision remains null.

## Independent public checks

The optional comparison below needs GnuPG. Omit `--fetch` for a cached
rerun. The [inventory](../../inventory-coverage.md) step with DuckDB
downloads additional public indexes. Add `--offline` with the completed
index cache and use a fresh coverage output directory.

```bash
"$py" -B "$p/check_upstream.py" --fetch "$work/review" "$work/upstream" > "$work/upstream.json"
uv pip install --python "$py" duckdb==2.0.1
rev=74401795299e7be1654b8dd0f72a8b41ab0f639e
"$py" -B "$d/inventory.py" --revision "$rev" \
  --sources-revision d816a027f196fc4fa25e17e3fa50815deac0e394 \
  --cache "$work/index" --out "$work/coverage"
W36MNL_INDEX="$work/index/kheavey/gentoo-linker-corpus/$rev" \
  W36MNL_CACHE="$work/cache" W36MNL_UPSTREAM="$work/upstream" \
  "$py" -B -m unittest discover -s "$p" -p 'test_*mnl.py' -v
```

Unset all three variables for small offline fixtures only. The full suite
also checks the pinned aggregate of all 399 debug indexes, compares the
one public use with g20 and exercises the reviewers with synthetic
private records and genuine public library bytes.

Netfilter and Gentoo serve the same archive as the sources dataset.
Gentoo `348e09172f95b0ff3dc2334931e62a8c9ef4ef14` has an ebuild matching
the base and the same DIST entries. This cannot identify the original
build tree. GnuPG reports VALIDSIG for the 2022-04-05 signature using
`37D964ACC04981C75500FB9BD55D978A8A1420E4` and **EXPKEYSIG**. The
certificate has expired. Check identity and trust independently.
The verifier uses an isolated keyring and a pinned public certificate.

Three unmarked bundled Linux headers match Linux 3.9 commit
`c1be5a5b1b355d40e6cf79cc979eb66dafa24ad1` under `include/uapi/linux`.
`netfilter/nfnetlink_conntrack.h` agrees directly. `netlink.h` and
`socket.h` each match after removing three `_UAPI` guard prefixes.
The comparison preserves Linux COPYING and `scripts/headers_install.pl`
for review. It cannot establish import history or which headers were
compiled. Review the other unmarked headers, generated build helpers,
license scope, attribution, corresponding source and relinking separately.
No special exception is assumed. The tools do not rebuild, replay links or run the loader. They cannot
verify the installed state of test builds or private captures.

## Bind an independently selected private batch

[bind36.py](bind36.py) follows the Flex `bind35.py` interface at
`rollup/corpus` commit `ca3a4f9d342e103ae84558f77ea1d178a98a9e02`.
It uses the reviewers in this checkout and runs offline. Set `target`
to the exact **consumer CPV** and repeat `--cpv` for additional targets.
Retain each immutable `recaptured/category__package-version/` directory
with `status`, `effective.json`, `records/installed.json` and all
`records/links-bfd/*.json`. Create an unedited
[ownership draft](../../review-owners.md).

```bash
"$py" -B "$d/review_owners.py" --captures "$work/recaptured" --cpv "$target" \
  --release-objects "$work/cache/objects.parquet" --out "$work/draft.json"
```

Make a UTF-8 `candidates.csv` with this exact header. For each selected
record copy the consumer CPV, 24-hex case ID, key from
`packages[cpv].candidates`, JSON basename and output verbatim. Quote fields
containing commas. Require unique IDs, digests and per-target basenames.
Public rows cannot supply the original capture digests.

```csv
cpv,case_id,capture_sha256,record,output
```

```bash
"$py" -B "$p/bind36.py" --work "$work/review" --captures "$work/recaptured" \
  --draft "$work/draft.json" --candidates "$work/candidates.csv" \
  --out "$work/supplement.json"
```

The CLI creates a new file with mode 0600. Add `--store DIR` for a shared store, otherwise
the CLI checks per-target `store/HH/SHA256.zst`. It verifies the pinned
review, texts, selected draft entries, successful GNU ld records, direct
response files, consumer terms and effective debug flags. CFLAGS and
CXXFLAGS must each end their optimization and debug levels at `-O0` and
one of `-g`, `-g2`, `-g3`. A full selection of draft targets also checks
the batch snapshot. For a subset `snapshot_checked` is false.

Read `uses` by consumer, original capture SHA-256, input group and
zero-based index. Check `targets` against `reference`. Matching requires
the base CPV, recorded build fields, exact owner, digest, size, observed
path, real path, ordered symlinks, input group and release membership.
Any conflicting use withholds libmnl for the entire selection. Only
libmnl membership and libmnl store bytes are checked. Missing private
ebuild and environment hashes remain gaps even on success.

| Exit | Meaning |
| --- | --- |
| 0 | Mechanical match. Inspect all gaps before use. |
| 1 | Report with no use, a withheld owner, an absent per-target store or unknown installed RESTRICT. A missing restriction stays absent, even when the reference has an empty value. |
| 2 | Invalid inputs, failed build, stale draft, missing object in a present or supplied store, integrity error or I/O failure. Discard partial output. |

Resolve gaps independently. For an exact match merge only the relevant
`owners[cpv]` into separate private [notice evidence](../../review-notices.md).
Use `--sources "$work/review"` or preserve its paths and hashes in a
combined source directory. Omit `--public-part` because it pins an older
manifest. The [metadata reviewer](../../review-metadata.md) accepts
`--base-recipes SHA256 "$work/review/base-recipes.json"` with the digest
above. Supply the consumer, other owners, reviewed selections and remaining
recipes separately. The supplement has no package decisions.
`review_required` stays true and `redistributable` stays false.
