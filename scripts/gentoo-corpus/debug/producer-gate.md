# Screen producers before replay

Run on a fixed local capture snapshot with the [packer dependencies](pack-contract.md).

```sh
uv run --script scripts/gentoo-corpus/debug/producer_gate.py \
  --captures recaptured --approval approval.json --store shared/store > gate.json
```

With the packer's approval file, supply the parent of the category__package
directories. Only records matching approved raw JSON hashes are screened.
The input owner map selects target inputs. Omit --store for per-package stores.

For early triage omit --approval. Supply a single capture or its parent.
The gate scans successful executable and shared links in records/links-bfd
apart from common configure probes. Without owners it assumes inputs outside
/usr, /lib and /lib64 belong to the target. Review that assumption before
acting on failures. Separate response files are excluded. Captured inputs
already include objects referenced through response files.

The gate verifies the size and SHA-256 of concatenated zstd frames once
per store and digest, including caching failures. Successful ELF inspection
is shared by digest across stores. It keeps metadata in memory and reads
one input at a time. Archives are not expanded. Target ET_REL inputs must
agree with the validator's .o, .lo, .os or .obj convention. Each x86-64
object needs one nonempty .debug_info and one unambiguous producer per
compilation unit. Every producer needs literal -g and final -O0.

| Recorded flags | Verdict |
| --- | --- |
| `-g -O0 -O` (fetchlog override) | reject |
| `-g -O0 -Os` | reject |
| `-g -O2 -O0` | pass |
| `-g` or `-O0` alone | reject |

Exit 0 means every candidate passed. Exit 1 means at least one failed.
Inspect cases by relative record path for capture_sha256, direct_objects
and errors. Join successful objects by SHA-256 to objects for debug_info_bytes
and ordered producers. Exit 2 indicates a setup or selection error.
Keep the report private since it includes local paths and compiler strings.

This is a pre-screen. It does not establish ownership, check link arguments,
replay, scan for private data, validate sources or run GNU readelf. Run
the existing capture, packaging and shard checks before publication.
For offline regressions with GCC and GNU binutils installed, run

```sh
cd scripts/gentoo-corpus/debug
python3 -m unittest test_producer_gate test_pack_recovery test_validate_shard
```
