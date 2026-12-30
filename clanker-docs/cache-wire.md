# From cache bytes to a relink decision

Run the [five native tests](../crates/bald-input-cache-store/tests/cache_wire.rs)
on Linux with the pinned Rust compiler.

```sh
cargo test --locked -p bald-input-cache-store --test cache_wire
```

The [historical admission checks](link-cache.md) modeled several services. These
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

## What a link gets from a cache

[CacheClaims](../verification/aeneas/CacheClaims.lean) states what opening a cache
file gives, for any bytes and any hash function. An `Image` is a file that holds
what a full link kept, with every checksum in place.

- `reads_back`: an `Image` gives the header, keys, notes and inputs that were
  written.
- `damaged`: any other bytes are refused, or give the same values. An input may be
  skipped, notes may be withheld, and a table or patch may be known to be damaged.

`damaged` assumes that no checksum fits bytes other than the ones it was computed
for (`Unforged`). A checksum has 32 bits, so this can fail by chance. It also excludes
the values in `Loose`, and the stamp and time of an input. Relinks rewrite these in
place, and **no checksum covers them**: the generation, code root, command hashes,
output identity and digest, and the hint that the last link was a relink. The revision
of the replacement state is stored with its complement. The decoder only refuses a
digest that Bald cannot write.

`Unforged` is acceptable because the claim is about damaged and stale caches. Someone
who can write a cache can also make checksums that fit; nothing here defends against that.

### What damage to the uncovered fields does

Each field was damaged with one flipped bit, all zeros and all ones, after full,
unchanged, in-place and re-placed links in several orders. Three more relinks of each
kind followed (20,550 trials on 2026-12-23, and 9,480 more with renamed inputs or
`-z rewrite-endbr`). **No damage gave a wrong program.**

| Field | Read as | Result of damage |
| --- | --- | --- |
| Command hashes | equal to this link's, or not | full link |
| Output identity, digest | equal to the output's, or not | full link |
| State revision | refused unless its complement fits | full link |
| Generation | names the side files of this cache | full link after an edit; an unchanged or in-place relink goes on |
| Code root | the hash of a tree, compared when it is loaded | full link; only `rewrite-endbr` and the Cortex-A53 fixes read it |
| Hint of a recent relink | picks a strategy | speed only |
| Stamp and time of an input | equal to the file's, or not | the input is hashed: speed only |

A damaged value is dangerous only if it becomes the value that a stale one would need.
For hashes, identities and stamps that is as unlikely as a checksum that fits.

[CacheStage](../verification/aeneas/CacheStage.lean) connects this to the Rust, for
the header, the notes, and each entry with its tables and patch. `opened` shows that
what `load` puts together meets the claim, and `written_opens` that an `Image` opens
whole.

The writer is proved step by step, in the order of the shipped code:

| Step | Theorem | Result |
| --- | --- | --- |
| `encode_prefix`, then `seal_notes` over the notes | [`front_written`](../verification/aeneas/CacheFront.lean) | The header, keys, notes and their checksum are in place. |
| `place` | [`placed`](../verification/aeneas/ImagePlace.lean) | The tables of each input get places behind all paths, each behind the one before. |
| `write_entries` | [`entries_written`](../verification/aeneas/ImageEntries.lean) | Every entry says where its path and tables are, and the path is there. |
| `fill`, once for each input | [`tables_stored`](../verification/aeneas/ImageTables.lean) | The six tables are at the places in the entry. |
| All of these | [`store_fills`](../verification/aeneas/ImageFilled.lean) | The file is `Filled`: only the checksums of its entries are missing. |
| `seal_at` for each entry | [`sealed_image`](../verification/aeneas/CacheWritten.lean) | The file is an `Image`. |
| `Image::write`, which does all of this after `place` | [`written`](../verification/aeneas/ImageWritten.lean) | If it returns `Ok`, the file is the `Image` of the header, keys, notes and records it was given, and the checksums it returns are those of the patches. |

These are assumed:

- `fill_parts` cuts a buffer at the given places and gives each part to one call of `fill`. Nothing else touches it (`FillsParts`).
  This is about threads and holds however the work is divided. The parts come from `split_at_mut_checked`, so they are separate.
- `String::as_str` returns, and `map` on an array gives the bytes of each hash key (`Library`).
- The writer of the patch gives back a buffer of the same length, as any function with a `&mut [u8]` does (`KeepsLength`). If `Image::write` returns
  `Ok`, it succeeded for every input, and `written` says that the file has what it made of zeros (`Patched`).
- `load` calls the proved functions for each entry.
- The memory map, the casts of `bytemuck`, what `size_of_val` returns for symbols and section lengths, and that the hash function returns.
- Lengths and counts fit in 32 bits (`Narrow`). Otherwise `encode_at` gives nothing, and the cache is withdrawn.

The writers of the GC table and the merged fragments are proved to fill the room that they asked for (`reach_given`, `merged_given`). All three leave
their padding alone, so they need a buffer that holds zeros. The new file does (it only gets its length), and `written` proves that each place still
does when its table is written.

`try_persist` had all of this inline. Now the placement and the entries are in
[bald-input-cache-image](../crates/bald-input-cache-image/src/lib.rs), and what writes the file is
[bald-input-cache-writer](../crates/bald-input-cache-writer/src/lib.rs).

Open is what the bytes of a patch mean in one case. `Prepared::encode_into` copies a finished blob or calls `PatchBlobPlan::encode_into`, for which
`read_back` is proved. For an unchanged archive member it takes the blob of the link before and puts this link's placement into it
(`write_placement`), which nothing proves yet.

`try_persist` itself is not translated. It gives `written` what that theorem asks for: the places of `place`, the count of the records,
the start of the paths and the length of the notes. It also decides what is recorded. It sorts the notes. It adds a record for each archive that holds
objects, behind those of the parser. And it gives two members of one archive with the same name different paths:
[`renamed`](../verification/aeneas/RecordNames.lean) proves that this changes nothing but the paths of members, so the record of any other input stays as the
parser gave it. Only such inputs are looked up by the parser of a later link: members have no key. A [test](../crates/bald/tests/elf/fast_relink_safety.rs) links an archive with
two members of one name and edits one of them.

The records added for patching after extraction have no parse key, including
objects loaded through `--start-lib`. Only a keyed lookup validates a GC
table or a merge scan. [Recording](../crates/bald-input-cache-records/src/lib.rs)
therefore omits both for these members. They still count as misses and keep
their patch data and placements. This uses the usual empty fields on disk.

The notes are bytes in that claim. [NotesImage](../verification/aeneas/NotesImage.lean) says
what they stand for: the files that a link read, the paths where it found nothing and
its direct inputs. The bytes store at most one such manifest (`notes_unique`).
[NotesWrite](../verification/aeneas/NotesWrite.lean) proves that the writer stores what it
is given, in exactly the room that `cache_notes_encoded_len` makes, for any iterators.
[NotesRead](../verification/aeneas/NotesRead.lean) proves that those notes read back
(`notes_read`), and that notes which can be read to the end are the ones that the bytes
store (`notes_said`). Its paths have to be UTF-8.

Two of an entry's tables are packed. [CacheGc](../verification/aeneas/CacheGc.lean) proves
that the reader of the GC table gives exactly the lists that its bytes store and refuses
all other bytes (`gc_read`), and that the writer stores them (`gc_written`). GNU and LLD
use different frame rules. The default reader selects GNU (`gc_default`), and neither
mode can reuse the other mode's table (`gc_wrong_mode`). A mutation swaps their revision
numbers, 7 for GNU and 8 for LLD.
[MergeScanBlob](../verification/aeneas/MergeScanBlob.lean) does this for merged sections.
Both take from `bytemuck` that a cast keeps the bytes.

The patch of an entry says what the link before knew of the object: which sections it had, their
sizes and hashes, where each went in the output, its symbols, frames and relocation records.
[PatchBack](../verification/aeneas/PatchBack.lean) proves that this reads back
(`read_back`). If `PatchBlobPlan::new` accepts an object, `encode_into` fills the buffer, and
`decode_patch_blob` gives the header, every table and the window proofs again. The kept relocation
records are where the blob says.

- The flags read back with the marks of the jobs: 128 for a dropped section and 64 for one that
  the layout made shorter.
- A section without a stored size or hash reads as zero, as `View` states.
- The theorem covers every target but riscv64, whose blobs also carry deletions.
- It assumes that each job names a section of the object and that the frame section is not number
  2³² − 1. The writer also returns no blob for a job that names another section.
- `check_order`, which looks at each window proof, is arbitrary: the reader calls it with the bytes
  for which the writer called it.

For the proof, the reader and the writer became one function for each table. For the same bytes, four objects
take 3 to 6% fewer instructions to read and 2 to 15% fewer to write, except that the smallest takes 0.3% more
to write.

A link takes the tables of an object from the entry with its path.
[CacheLookup](../verification/aeneas/CacheLookup.lean) proves that this entry must have the
size, time, stamp, symbol counts and symbol table hash that the link read
(`belongs_exact`), and that every cached name must end inside the string table
(`bounds_exact`). Then the checksum of the tables is compared.
[CacheAnswer](../verification/aeneas/CacheAnswer.lean) proves this for `lookup` as a whole (`lookup_exact`). An entry for other bytes
passes only if all of these agree: a file whose stamp did not change is taken to be the same.

The checksums of an entry's names, tables and patch are compared when they are first
used. Until 2026-12-23, a relink that places changed objects again used patches and
symbols without comparing them. In a trial with one flipped bit in each of the 624
bytes of a patch, 449 were used unnoticed, and 6 of the programs crashed. Now `EntryView` only gives out
parts that fit their checksum, and
[such a relink](../crates/bald-elf-replace-relink/src/lib.rs) falls back to a full link
if a part did not. `a_damaged_record_of_an_object_is_not_laid_out_again` tests this.

Comparing the names of all objects costs no time that could be measured. The trial of
2026-12-24 relinked a program of 80,000 objects with 3.2 million functions (a cache of 634 MB)
after an edit of one object, on 4 cores. Over 150 pairs of relinks, a build that skips the
comparison took 369 ms, as did the real one. The mean difference was 1.0 ms, with a standard
error of 2.4 ms; a build against itself differed by 1.5 ms, with 3.1 ms. Most
searches of all names run on the worker threads, and the first one to reach an object compares it. The comparison covers all objects: with one bit
of a name flipped in any of 8 objects, the real build linked in full and the other did not notice.

## Objects that a link names anew

A relink that re-places objects records in `<cache>.elf-replace` where each one is, by
its name. Until 2026-12-23, only a changed object took the name that the link gave it.
An object under its old name was not found at its next edit, and the edit went to where the full
link had put the object. **The program then kept the older code, from a cache with no damage.**
It took names that change at each link, such as GCC's `/tmp/ccXXXXXX.o`; the random part
of a rustc unit's name was always left out.

Now [`Renames::follow`](../crates/bald-elf-replace-names/src/lib.rs) renames all objects
whenever the state is saved, and a relink that only renames such inputs saves the state too.
So the state names each object as the cache does. No proof covers this;
`inputs_named_anew_by_every_link_relink_as_a_fresh_link_would` tests it.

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
