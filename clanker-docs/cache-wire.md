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
