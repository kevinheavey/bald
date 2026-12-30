# Bind SSLBase notices to selected private inputs

Use `bind35.py` offline with Python 3.11+, PyArrow 17+ and zstandard 0.22+.
It produces a private [notice review](../../review-notices.md) supplement
for the installed `dev-libs/openssl-3.5.9` only. Keep the captures, store,
draft, stage and report outside Git and any public staging directory.

## Inputs and invocation

1. Follow [SSLBase extraction](README.md) using the public corpus revision
   `74401795299e7be1654b8dd0f72a8b41ab0f639e`, pilot
   `gentoo-debug/recovery-20261230/w001/part-01` and sources revision
   `d816a027f196fc4fa25e17e3fa50815deac0e394`.
   Retain the complete output directory as `$work/stage`. The join pins
   `base-evidence.json` to SHA-256
   `41feb6f988c64070df6b7585b30d52258e5ee1325bfe659c08760bb611b66255`
   and `base-recipes.json` to
   `0876f7d412a49695b22ed94787a043cf5ef5a6f6cdb8c9f44a4afdf7fe49cd72`.
   It checks all ten upstream files and the Gentoo Apache text.
2. Use the [root objects.parquet](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/resolve/74401795299e7be1654b8dd0f72a8b41ab0f639e/objects.parquet)
   from that corpus revision as `$work/objects.parquet`. Its SHA-256 is
   `0c82b5f1612d2baee71571449e0adca3f33c5931b1cc6d3ef267805f6fb9ee42`.
   The pilot's object index covers a different set of files.
3. Work from the repository root with immutable, completed captures.
   Set `work` to the private directory and `record` to the chosen original
   `records/links-bfd/*.json` file. The example uses a libstrophe consumer.
   Use an existing unedited [ownership draft](../../review-owners.md)
   or generate a fresh one with the first command.

```sh
umask 077
d=scripts/gentoo-corpus/debug
target=dev-libs/libstrophe-0.14.0
python3 -B "$d/review_owners.py" --captures "$work/recaptured" \
  --cpv "$target" --release-objects "$work/objects.parquet" --out "$work/draft.json"
digest=$(sha256sum "$record" | cut -d' ' -f1)
python3 -B "$d/shared_inputs/SSLBase/bind35.py" \
  --stage "$work/stage" --draft "$work/draft.json" \
  --captures "$work/recaptured" --release-objects "$work/objects.parquet" \
  --select "$target" "$digest" --out "$work/ssl-supplement.json"
```

Repeat `--cpv` when drafting multiple targets. Repeat `--select TARGET SHA256`
for each selected raw record. A case ID can repeat across captures. Every
draft target must remain available for a fresh scan of the candidate maps,
exclusions, installed and effective metadata, release matches and snapshot.
An edited draft, excluded record or stale digest fails. A target `status`
file, when present, must record zero. Use `--store PATH` for a shared store.
The default is `$work/recaptured/CATEGORY__PF/store` per target.

## Reading the result

* Exit 0 writes a new mode 0600 report with `review_required` true. Check
  `selected` by target, capture SHA-256, input group and zero-based index.
  Each match keeps the original path, installed name, resolved object, link
  chain, byte count and both uncompressed and stored SHA-256 digests.
  `reference` describes the public build. The installed and effective
  SHA-256s identify the private snapshots.
* Exit 1 writes a report with `issues` and empty `owners`. No selected match,
  or any conflicting OpenSSL observation, withholds the whole supplement.
  Unrelated links have empty match lists. Do not reuse partial matches.
* Exit 2 indicates invalid inputs or an I/O failure. Discard partial output.
  The command refuses to overwrite an existing file.

The installed row must match the pinned recipe flags including BINPKGMD5,
LICENSE `Apache-2.0`, literal USE and both compiler flags. Additional base
VDB checks cover SLOT, BUILD_ID, BUILD_TIME, CHOST, repository, EAPI and
LDFLAGS. RESTRICT must be explicitly `test` as in the installed and saved
environments. The join never fills in missing restrictions. It checks any
reported recipe location, ebuild hash and environment hash for conflicts.

Only the installed libssl and libcrypto `.so` links and `.so.3` files qualify.
The original path, VDB name and resolved path must all have the exact
owner in `installed.json`. The draft must agree. Accepted directories are
`/usr/lib64`, `/lib64` through its recorded link and the pinned GCC 16
`/usr/lib/gcc/x86_64-pc-linux-gnu/16/../../../../lib64` walk. Linux repeated
slashes are allowed. Arbitrary parent walks, copied files, missing links
and response files cannot establish a match. Every selected occurrence is
checked against the installed size and SHA-256. The join decompresses
`HH/SHA256.zst` in the appropriate store and verifies the actual bytes.

After independent review merge only the exact `owners` entry into the
private evidence for `review_notices.py`. Preserve the stage's relative
files under `--sources` and use its matching base recipe. Supply the
consumer and other owners separately, with the independently reviewed
package selection and complete path mappings. The supplement contains
no package approvals, role decisions or redistribution clearance.

Read `gaps` even on success. The installed collector omits private ebuild
and build environment hashes. A match cannot authenticate the capture or
prove a reproducible build. The pinned sources lack this CPV. Signature
authentication, complete corresponding source, generated code, file-specific
credits and consumer linking terms still need review.

## Reproduce the checks

Run `python3 -B test_bind35_SSLBase.py -v` here. Set `SSLBASE_CACHE` to the
extractor's input cache to regenerate both pins and check every supported
route against the base tar with [owner_paths.py](../../owner-paths.md).
Also set `SSLBASE_INDEXES` to the [complete invocation index root](../../case-duplicates.md)
for the pinned revision to check the published input metadata.

The two pilot links have zero OpenSSL inputs. Across 399 debug indexes,
1,179 occurrences in 734 distinct case IDs matched this provider. The
release index had 21,842 occurrences. These counts include repeated links.
For a positive control at the same revision,
`gentoo-debug/queue-20261228/w001/part-01` case
`46276defb91fefe764f56614` links libstrophe against both libraries through
the GCC path. A fresh isolated GNU re-link using the public objects and
pinned base reproduced its output SHA-256 and both pilot outputs.
These controls exercise public inputs only. They supply no private
campaign evidence.
