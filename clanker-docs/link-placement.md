# Recovering live placement from Rust cache files

[LinkPlacement](../verification/LinkPlacement.lean) reconstructs a second
layout for every successful warm link in the [static history](link-history.md).
The executable supplies PT_LOAD mappings. The cache supplies positions.
The input objects supply section identities, sizes and liveness.

## Which records apply

The [capture step](../verification/link_placement.py) saves the cache and
the optional `cache.elf-replace` file immediately after the warm link.
It verifies patch-blob checksums and the replacement-file checksum with
libxxhash. For a current replacement it also checks the full 128-bit
XXH3 identity against the cache, mapping a zero hash to one as Rust does.
The Lean reader takes both byte arrays and the invocation.
Regular input keys follow command order. Archive member keys combine
the archive path with the member name decoded from its GNU ar header and optional long-name table.

* In the [full-link cache](../crates/bald-input-cache-format/src/lib.rs),
  each object's [patch blob](../crates/bald-input-cache-types/src/patch_header.rs)
  contains a table of copy jobs. The reader computes the table offset
  from section flags, symbol counts and FDE counts. A nonempty job
  gives a section index, size and physical file offset. The checker
  translates the whole span back to a virtual address.
* A [replacement record](../crates/bald-elf-replace-state/src/lib.rs)
  supersedes all original copy jobs for the same object. It supplies
  virtual addresses indexed by section. The checker pairs these with
  the object's loaded ranges, verifies execute permissions and recovers
  file offsets through PT_LOAD. An additional retained jump range must
  agree with the recorded public entry and room. For each recorded
  definition the owner and body must agree with current resolution.
  For `target` the public entry must equal the physical function pointer.

A replacement file can outlive its full link. The reader uses its records
only if generation and output size both match. Lean checks that the
revision and its complement agree and that folding the revision yields
the stored checksum, allowing for the zero hash. A missing or stale file
is valid only for a zero revision. The theorem `stale_ignored`
shows that any recognizable mismatched file has the same effect on the
Lean audit as an absent file, regardless of the remaining bytes.

## What the checker establishes

`Certified.exact` relates each effective nonempty record to a live
input section in both directions. The checker requires a permutation
with unique section identifiers, preserving multiplicity, size, address
and file offset. The synthetic absolute assignment requires no storage.
`audit_sound` shows that the layout assembled from these records equals
the layout recovered independently through output labels. The replay
uses the cache-derived result as the proposed repair layout.

The default run checked 843 live contributions across 107 warm images,
including 75 replacement object records. The triples walk checked 4,435
contributions and 448 replacement objects across 556 images. The
negative controls change a copy destination, revision, complement,
replacement generation, section address and function body independently.
They pass damaged snapshots directly to Lean. A separate control checks
that capture rejects a different identity with the same folded checksum.

Run the [history replay](link-history.md#reproduction) to reproduce the
checks. The reader targets the Linux x86-64 fixture with the current
cache format, fully replaced objects and optional state. It excludes
required archive ledgers, TLS, debug records and partial replacements.
The theorem concerns placement evidence left by successful links. It
does not model every Rust allocation decision, future cache admission,
crash recovery, or integrity of unrelated cache fields.
