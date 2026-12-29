# Private path evidence for debug captures

Use Python 3.11+ with an immutable base.tar and completed raw records.
Keep the report private. Run from the checkout root.

```sh
d=scripts/gentoo-corpus/debug
python3 "$d/test_owner_paths.py"
python3 "$d/owner_paths.py" --base-tar "$base" \
  --path /usr/lib64/libm.so.6 --path //usr/lib64/libm.so.6 \
  --path /lib64/libresolv.so
python3 "$d/owner_paths.py" --base-tar "$base" \
  --installed "$capture/records/installed.json" \
  "$capture"/records/links-bfd/*.json > "$private/paths.json"
```

Use one capture snapshot per invocation. The optional installed map can
contradict a match but cannot supply one. Join each observation by SHA-256
of the original JSON, field and zero-based index. Keep exact path keys.
A probe reports only base_owner. A capture owner additionally requires
size, SHA-256, matching symlinks and agreement with any recorded real path.
The tool trusts capture metadata and does not decompress store objects.
Verify the store separately. No review decisions or packer inputs are written.

Exit 1 retains the report when any observation has issues. Expect unresolved
build products, generated configuration and added dependencies. Inspect each
issue independently. Multiple VDB entries at one resolved name block a match,
even for identical bytes. Different captured digests or sizes at one resolved
path invalidate all its observations in the run. MD5 checks Portage CONTENTS
consistency only. Neither basename nor digest alone establishes ownership.

## Pins

Use kheavey/gentoo-linker-corpus at
`74401795299e7be1654b8dd0f72a8b41ab0f639e`, under
`gentoo-debug/recovery-20261230/w001/part-01`. Check provenance.json,
root-symlinks.json, base-recipes.json and invocations.parquet against SHA256SUMS.
For the runtime follow the pack download and base.tar steps in
[the MathDeps instructions](retries/MathDeps/README.md) using the release
and pack digest in provenance.json. The auditor verifies the uncompressed
tar before parsing it and resolves links entirely inside that archive.

The glibc ebuild in kheavey/gentoo-linker-corpus-sources at
`d816a027f196fc4fa25e17e3fa50815deac0e394` matches base-recipes.json
(SHA-256 `68a2722d5aa10ab24c1b1d345516aebb7fe027f45aad14ee78a2d76eac952177`).
Source metadata alone does not establish installed ownership.

## Observations on this base

The installed sys-libs/glibc-2.43-r7 CONTENTS SHA-256 is
`ea518b880968b8cf8610237b919cb49be0cfdc0fba0c08e8e499a6dd0b5876ea`.
The archive and root-symlinks.json agree on `/lib64 -> usr/lib64`.
Each resolved object has one VDB claim and its MD5 matches.

* Both `/usr/lib64/libm.so.6` and `//usr/lib64/libm.so.6` reach the
  object listed at `/lib64/libm.so.6` on line 15. Linux treats the leading
  slashes alike. The 1,128,648 bytes hash to SHA-256
  `939372cfd195c108af1d9e6ee916342de3351d23a2713d5a2ad79c8c9e10d309`.
  At the same dataset revision, gentoo-debug/wave-20261228/g01 case
  `dd59e429a453134338bef800` reports the single-slash path with this hash.
* `/lib64/libresolv.so` traverses `/usr/lib64/libresolv.so` (line 46)
  pointing to `../../lib64/libresolv.so.2`. This crosses /lib64 again.
  The capture records each link once. The report retains every hop.
  Line 19 lists `/lib64/libresolv.so.2`. The resolved 63,920 bytes hash to
  SHA-256 `37adcbb9dce2ea60e73c5bd7d6d9d4c560b683793101e43e7c013fac4ef9adc9`.

The collector indexes literal VDB paths. Trying the input and its realpath
can miss both the intermediate link and the pre-merge object spelling.
Neither part-01 case contains these requested inputs. Of 38 pilot inputs,
32 matched base files (14 glibc and 18 GCC). Two build products and four
loader configuration observations had no matching base object claim.
These checks cannot establish what bytes were used in a private build.
