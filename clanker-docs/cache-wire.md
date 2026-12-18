# From cache bytes to a relink decision

Run the [five native tests](../crates/bald-input-cache-store/tests/cache_wire.rs)
on Linux with the pinned Rust compiler.

```sh
cargo test --locked -p bald-input-cache-store --test cache_wire
```

The [Kani admission checks](link-cache.md) model several services. These
tests exercise the production implementations together. A link records
one real file dependency and requests an output digest. The
[store](../crates/bald-input-cache-store/src/lib.rs) persists the cache.
Each attempt opens a new session, maps the file through the
[decoder](../crates/bald-input-cache-format/src/lib.rs) and calls
[fast_relink](../crates/bald-fast-relink-cache/src/lib.rs). The initial
attempt must return a null plan. The tests check each refusal reason and
whether [restoration](../crates/bald-output-retain/src/lib.rs) already
moved the retained copy into place.

| Change | Required outcome |
| --- | --- |
| Every strict prefix of the cache, and 920 individual bit flips across the immutable header fields, their checksum and the complemented ELF revision | Header decoding fails. |
| One flipped bit anywhere in the notes or their checksum | The loader withholds unsealed notes. Admission reports `ManifestMissing`. |
| Resealed notes with an impossible record count | `ManifestRejected` |
| Withdraw both command keys, or copy the same cache under another basename | `NullVetoed` or `CommandChanged`, respectively |
| Every strict prefix of the 40-byte copy stamp and each of its 320 individual bit flips | `OutputChanged`, with the destination still absent |
| Disowned output, different recorded mtime, or occupied destination | Restoration declines. |
| Coarse clock and an intact retained copy | The missing seal forces `OutputChanged`. The correct seal permits a null plan. |
| Fine clock, valid stamp and a different retained image of identical length and mtime | Restoration succeeds, then the manifest-only digest check reports `OutputChanged`. The restored bytes are still present. |

The stamp is encoded independently from the copy's stat fields. The test
uses the production rename and validation paths. It never executes an
output or commits a relink plan. The final row matters because a refusal
can follow a successful restore.

## Format and table checks

The header round trip covers 192 combinations of strict and rename key
presence, three flags, ELF revision presence and three digest forms.
It checks every name-hash key and rejects installing a cache over
conflicting keys.

A separate synthetic one-entry image exercises the real row encoder,
seals, mmap index and parse lookup. The test flips each bit separately
in the 152-byte descriptor, three-byte path, five table regions and
patch blob (1,880 mutations). It checks whether the row survives, whether
the parser can reuse its tables and whether the patch checksum holds.
GC and merge tables become visible only after successful parse lookup.
A resealed misaligned GC region must still fail the mmap bounds and
alignment check. The table and patch payloads test integrity and access
control at the cache boundary. Their internal linking semantics are
outside this test.

These are finite tests. They do not establish checksum collision resistance,
safe recovery from arbitrary coordinated changes, the completeness of
dependency recording, or behavior under concurrent filesystem changes.

## Proof of the Linux copy stamp

[LinkCacheWire](../verification/LinkCacheWire.lean) checks the retained
copy's stamp for all five unsigned 64-bit fields. `round_trip` recovers
size, mtime, inode, device and ctime in that order from 40 little-endian
bytes. `intact_exact` characterizes acceptance for arbitrary side-file
contents, failed reads, failed stats and nonregular files. For a stamp
written from an earlier stat, `reuse_exact` proves that the gate succeeds
exactly when every current metadata field matches.

Run `scripts/check-aeneas.sh PATH_TO_BUILT_FORK`. [Aeneas](../scripts/cache-stamp-aeneas.sh)
translates the production stamp, store loop and comparison. The Rust
harness supplies arbitrary metadata and read outcomes, uses a byte slice
for saved contents and specializes the generic store to little-endian
`u64`. [Control checks](../verification/aeneas/control/Retention.lean)
inspect the unmodified functions, closures and call arguments on Linux.

[Lean](../verification/aeneas/LinkCacheWireRefines.lean) proves the
iteration and each write, covering the 40-byte buffer at offsets 0, 8,
16, 24 and 32. The returned decision agrees with
[the contract](../verification/LinkCacheWireMir.lean) for arbitrary
metadata, file type and saved bytes, including missing files and failed
reads. The filesystem, the harness boundary and standard library models
remain trusted. Matching metadata alone cannot exclude a change that
preserves all the observed fields. The digest and output checks above
cover separate steps in admission.
