# Private evidence for net-libs/libpsl-0.23.3

The shared input is the **base** copy of `/usr/lib64/libpsl.so.5.3.8`.
The release also built libpsl as a target and installed different binaries.
Keep the two sets of hashes separate. Both commands below write private
review material only. They leave `review_required` true and
`redistributable` false and make no package or role decisions.

## Recover the public evidence

Run from the Bald root with curl, uv and about 4 GiB of free disk space.
Keep the work directory outside Git and any public staging area. These
commands use Python 3.13 and the tested dependencies.

```sh
umask 077
work=$(mktemp -d)
d=scripts/gentoo-corpus/debug
p=$d/shared_inputs/W36Psl
uv venv --python 3.13 "$work/env"
uv pip install --python "$work/env/bin/python" \
  duckdb==2.0.1 pyarrow==27.0.0 pyelftools==0.33 zstandard==0.26.0
. "$work/env/bin/activate"
python -B "$p/test_w36_psl.py" Offline -v
export W36PSL_CACHE="$work/cache"
python -B "$p/owner_psl.py" --fetch "$W36PSL_CACHE" "$work/review"
python -B "$p/owner_psl.py" "$W36PSL_CACHE" "$work/repeated"
diff -qr "$work/review" "$work/repeated"
```

Only `--fetch` enables anonymous HTTPS downloads in the extractor. It fills
missing cache entries, checks existing ones and prints the final evidence
SHA-256. Use a fresh output path with an existing parent each time. The
extractor reads archive members, ELF and saved shell declarations as data.
It never sources the environments, loads the binaries or runs upstream code.
A changed GitHub API response, including formatting, fails its byte pin.

The [Flex reader](../Flex/recover_flex.py) supplies the three pinned
`SHA256SUMS` manifests and checks release files and object ranges. The pins are

* `kheavey/gentoo-linker-corpus@74401795299e7be1654b8dd0f72a8b41ab0f639e`
  with pilot `gentoo-debug/recovery-20261230/w001/part-01`
* `kheavey/gentoo-linker-corpus-sources@d816a027f196fc4fa25e17e3fa50815deac0e394`
* Gentoo tree `57dec8dc002a965c647f8d7acd4ffb459e7a31fc` and base tar SHA-256
  `856d1ed53415d68899494d9f240c66e08892ae1942998cd78337d65631590843`

The pilot records release `40f33a94d8b040ddd770db6f50aab95fea256127`.
Its release file pins agree with the requested revision. Neither pilot case
uses libpsl. The extractor also verifies separate manifests under `gentoo-debug/`
for `wave-20261228-b/g01` (earlier recipe and notice) and
`recovery-20261229/w037/part-03` (two additional literal paths).
Only the base pack is downloaded in full. For six other objects it checks
the indexed ranges, zstd frames, uncompressed sizes and SHA-256.

### Reviewer files

| File under `review/` | SHA-256 |
| --- | --- |
| `evidence.json` | `29d9448f9aceff0d98393c9adb6786ddf5709abdd850e8f5f3864b0e63c98630` |
| `base-recipes.json` | `c0917b3e21340ea2a3505498aebe0b2f79b26addc0c3676cfe17cd56078fc76c` |
| `references.json` | `610df3db7e23a2ab44d73122244d00195194a798feeaf3231abb5d830500107f` |
| `debug-references.json` (optional) | `a45fd1bdc9397177a226c91db24590ea46a6fa1623aada1b9f543e157cd9dfe1` |

`evidence.json` records provenance, object coordinates, package snapshots,
archive member hashes, VDB and release build facts and a proposed owner entry.
`W36Psl/` holds its original attribution files, line excerpts and Gentoo texts.
`distfiles/` holds the verified release archive. The single installed recipe
uses [base_evidence.py](../../base_evidence.py) and restores the checked
`RESTRICT` field and distfile size. Provide the recipe to
[review_metadata.py](../../review_metadata.py) with
`--base-recipes SHA256 PATH` and `--distfiles "$work/review/distfiles"`
alongside the independent consumer inputs. Resolve conflicting rows before use.

### Source and notice review

The sources dataset lacks this CPV in `sources`, `configurations` and
`variants`. The saved archive name and URI lead to the
[upstream release](https://github.com/rockdaboot/libpsl/releases/download/0.23.3/libpsl-0.23.3.tar.gz).
The [Gentoo mirror](https://distfiles.gentoo.org/distfiles/cc/libpsl-0.23.3.tar.gz)
has the same 7,830,615 bytes, SHA-256
`93941f85a1e7bd593fa94f299233cb5dfc91cd144fd9a78a6ceb75001c5b03be`.
Both Gentoo Manifests agree on size, BLAKE2B and SHA512. The installed and
target ebuilds match the tree and base repository. The extractor checks
`metadata.xml` and 16 inherited eclasses. The base has empty `REPO_REVISIONS`.
The eclasses present in the repository may differ from those at build time.

The annotated tag resolves to `c486db8d221cbac55f87508d4da4db4497760997`.
The extractor checks 19 tracked members against Git blob IDs and verifies
the `COPYING` symlink to `LICENSE`, distributed as equal regular files.
The list gitlink `e1b8015c3b2f0f4f8c18659c2480fc1a22c07b20` supplies the same
`public_suffix_list.dat` bytes. The 56,267-byte table in `src/suffixes_dafsa.h`
and the list's embedded SHA-1 identifier each occur once in the base and
target libraries, the uninstalled link and the target `psl.c.o`. This does
not demonstrate regeneration or establish the historical build inputs.

Review these obligations and credits before any redistribution.

* Preserve the contributor grants, public header and documentation credits.
  Gentoo records `LICENSE=MIT` and `RESTRICT=test`.
* Review Chromium's BSD terms, disclaimer and non-endorsement clause for
  the linked lookup code and installed generator. Keep both file credits.
* Review MPL-2.0 source availability and delivery for the list and its
  generated representation. The generic MIT and MPL texts come from the
  pinned sources dataset.
* Check Paul Vixie's IPv4 credit, the musl IPv6 attribution and the conditional
  Costello Punycode grant. The separately verified musl 1.2.6 `COPYRIGHT` is
  reference material. Upstream leaves the precise musl revision unspecified.
  Both libraries import `idn2_lookup_u8` with `idn` enabled.

### Installed roles and consumers

[owner_paths.py](../../owner_paths.py) resolves all four spellings inside
the base, checking unique VDB claims, symlink targets and bytes. `CONTENTS`
lines 7, 6 and 3 describe `libpsl.so` → `libpsl.so.5` → `libpsl.so.5.3.8`
under `/usr/lib64`. The base library is 83,904 bytes with SHA-256
`51100068c02b613da4f5ecb5a47b42de8b857914b418d9ae1c995a4ef5d9dd7f`.
Its build time is `1796577447`. The release index contains 382 uses in 18
consumer CPVs, 213 through the linker name and 169 through the SONAME.
These include 14 failed links. The full-build dependency snapshots agree
with the base. They cannot identify installations for separate test builds.

The target GPKG has build time `1797350455`. Its ELF files differ from the
base while all other installed entries agree. The release runtime map, Meson
install rules and GNU build IDs support the two published shipped roles.

| LLD case | Link output | Installed path | Installed bytes |
| --- | --- | --- | ---: |
| `a413942b1f7cdf4a5d2cba18` | `src/libpsl.so.5.3.8` | `/usr/lib64/libpsl.so.5.3.8` | 75,480 |
| `2d2209384d192bcc5401ba9f` | `tools/psl` | `/usr/bin/psl` | 15,264 |

Three relocatables match the source names and expected symbols. The tool
link reused the 78,688-byte library output whose `.text` and `.rodata`
match the installed target. Only metadata is available for the uninstalled
tool output. `psl-make-dafsa` is an installed script. The 19 probes, five
test links and three internal links receive no installed role here.

## Optional public debug inventory and complete tests

```sh
revision=74401795299e7be1654b8dd0f72a8b41ab0f639e
sources=d816a027f196fc4fa25e17e3fa50815deac0e394
python -B "$d/inventory.py" --revision "$revision" --sources-revision "$sources" \
  --cache "$work/index" --out "$work/coverage"
export W36PSL_INDEX="$work/index/kheavey/gentoo-linker-corpus/$revision"
python -B "$p/owner_psl.py" --indexes "$W36PSL_INDEX" "$W36PSL_CACHE" "$work/audit"
python -B "$p/test_w36_psl.py" -v
```

Use `inventory.py --offline` for an existing inventory cache. The 14 small
tests need no data. The three integration tests use the local cache, with
the all-shard check requiring `W36PSL_INDEX`. The optional sidecar covers
399 debug indexes and 108 uses in 45 CPVs across 19 parts. Of these,
106 use `/usr/lib64/libpsl.so.5`. The other two use `/usr/lib64//libpsl.so.5`
and `/usr/lib64////libpsl.so.5`. Preserve every slash. Only 13 published IDs
match the case ID recomputed from public fields. Public indexes cannot
recover the private capture digests.

## Bind a private selection offline

`bind36.py` follows `shared_inputs/Flex/bind35.py` from `rollup/corpus` at
`ca3a4f9d342e103ae84558f77ea1d178a98a9e02` and runs on main's helpers.
Keep the original successful `recaptured/category__package-version/` trees
with `status`, `effective.json`, `records/installed.json`, all
`records/links-bfd/*.json` and the private stores. Set `target` to the
consumer CPV. Repeat `--cpv` as needed for the original, unedited
[ownership draft](../../review-owners.md).

```sh
objects=0c82b5f1612d2baee71571449e0adca3f33c5931b1cc6d3ef267805f6fb9ee42
python -B "$d/review_owners.py" --captures "$work/recaptured" --cpv "$target" \
  --release-objects "$W36PSL_CACHE/$objects" --out "$work/draft.json"
```

Independently select records into UTF-8 `candidates.csv` with this exact header.
Copy each key of `packages[cpv].candidates` and its case ID, record basename
and output verbatim. Quote commas. Case IDs and digests must be unique across
the selection, record names within a consumer.

```csv
cpv,case_id,capture_sha256,record,output
```

```sh
python -B "$p/bind36.py" --work "$work/review" --captures "$work/recaptured" \
  --draft "$work/draft.json" --candidates "$work/candidates.csv" \
  --out "$work/libpsl-supplement.json"
```

Use a new output file (mode 0600). The join rechecks the evidence and all
referenced files. It rescans selected consumers and checks the batch snapshot
only when every target is present (`snapshot_checked`). It requires successful
debug GNU ld candidates with effective terms, `-O0` and `-g`, `-g2` or `-g3`.
Each use records the original capture hash, group, index and raw path. Check
`targets`, `reference`, `uses` and `gaps` even after success.

* Exit 0 means all selected libpsl uses agree on the installed package fields,
  path, owner, ordered symlinks, size and release digest. The join verifies
  the private `store/HH/SHA256.zst` or the shared directory given by `--store`.
* Exit 1 writes a report withholding libpsl for the entire selection if there
  is no use, a conflict or a missing per-consumer store.
* Exit 2 signals invalid inputs, stale evidence, failed builds or I/O and
  integrity errors, including missing objects in present stores. Discard any
  partial output.

Use only the matching `owners` entry in separate private
[notice evidence](../../review-notices.md) for that selection. Supply the
consumer, other owners and decisions independently. Use `review/` as
`--sources` and omit `--public-part`, which pins an older manifest.
Normal collection omits installed ebuild and saved environment hashes.
The join reports missing hashes and checks supplied ones. Confirm private
build history, other inputs, roles, privacy, replay, source completeness
and redistribution rights separately. The tests use synthetic private
records. No real private captures, rebuilds or signature checks are included.
