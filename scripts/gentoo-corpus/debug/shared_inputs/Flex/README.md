# Flex and Readline shared input review

Use Python 3.12, curl and a private directory outside the checkout. From this
directory run the following commands with a fresh output path.

```sh
work=$(mktemp -d)
uv venv --python 3.12 "$work/env"
. "$work/env/bin/activate"
uv pip install duckdb==2.0.1 zstandard==0.26.0
python recover_flex.py "$work/cache" "$work/stage"
python -B test_flex.py "$work/cache"
python recover_flex.py --offline "$work/cache" "$work/repeat"
diff -r "$work/stage" "$work/repeat"
```

The first run fetches public files anonymously, including about 270 MB of
indexes. It verifies pinned SHA256SUMS, individual files, Gentoo DIST sizes,
BLAKE2B and SHA512, and raw object sizes and SHA256 after range downloads
and zstd decompression. Reuse the cache offline. Discard partial stages.

The pilot at gentoo-debug/recovery-20261230/w001/part-01 has no input
owned by either CPV. The root invocations and shared objects at
74401795299e7be1654b8dd0f72a8b41ab0f639e give these results.

| Owner | Resolved file | Input occurrences | Object packages |
| --- | --- | ---: | ---: |
| sys-devel/flex-2.6.4-r6 | /usr/lib64/libfl.a | 593 | 144 |
| sys-libs/readline-8.3_p6-r1 | /usr/lib64/libreadline.so.8.3 | 2596 | 240 |
| sys-libs/readline-8.3_p6-r1 | /usr/lib64/libhistory.so.8.3 | 104 | 20 |

In stage/flex.json, inputs is keyed by uncompressed SHA256. Each entry
retains the recorded path spellings, symlink chains, example case IDs and
pack coordinates. Match digest, size and path against each new capture and
verify installed ownership separately. Keep the original path as the
input_owners key. Merge only needed owners into private review evidence
alongside independently selected packages and recipes. Pass stage as
`--sources` to [review_notices.py](../../review-notices.md). Omit
`--public-part` since that option pins an older manifest. The test uses a
mock consumer to exercise the interface. No capture approval is produced.

License and restriction values come from root packages and licenses tables.
Verify them against installed records. The provenance map records USE,
the tree commit, archive, ebuild, Manifest and patches. Readline matches
the configuration and seven distfiles at source revision
d816a027f196fc4fa25e17e3fa50815deac0e394. Flex is absent from both source
indexes. Its recipe and four local patches come from the release's Gentoo
commit 57dec8dc002a965c647f8d7acd4ffb459e7a31fc. Its archive and autotools
patch come from Gentoo mirrors. Both generic licenses use the source release.

Review both Flex runtime files, COPYING and AUTHORS alongside Gentoo FLEX.
The latter includes advertising language absent from upstream COPYING.
The scanner permission addresses generated scanners. Readline includes
COPYING, README (see Usage) and the opening notices through the copyright
comment of all 63 top-level C and header files. No linking exception was
identified. Review GPL-3+ obligations for both libraries. These are original
archive bytes before patching. No rebuild, complete attribution audit,
corresponding source determination or license clearance is implied.
