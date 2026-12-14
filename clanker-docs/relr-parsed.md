# Starting and restarting an edit from ELF bytes

The [file history proof](relr-files.md) took a fixed segment list, two
tag destinations and an initial checkpoint as inputs. The new proofs
derive these from the linked image and a field manifest. They also cover
the second pair of dynamic tags needed for ELF64 RELA.

## What successful parsing establishes

[Metadata.parse_sound](../verification/RelrParsed.lean) starts with a
successful call to the executable `Elf.parse`. The result is a structural
description of the input bytes, independent of a source manifest.

* The ELF class determines the header dimensions and the machine.
  The program header count and start are read from the file. The whole
  array fits. Its entries yield the returned segments in order.
* Exactly one header is PT_DYNAMIC. Its bytes map through PT_LOAD and
  fit in the file. The scan yields the complete nonzero key prefix, in
  order, without duplicates and terminated by a complete null row.
* The RELR and residual table tag triples are each wholly absent or
  complete. Present tables have the exact declared address, length and
  stride. Their full spans are mapped, with no truncated final record.
* The action list starts with exactly the sites decoded from the
  indicated packed bytes. The remaining operations read each i386 REL
  or x86-64 RELA record in file order. Each has type 8 and symbol zero.
  An optional relative count is bounded by the residual row count.

The proofs follow the actual range loops for tags and residual actions.
The scan invariant accounts for the reversed accumulator, the offset at
the start of the remaining suffix and early return on DT_NULL. These
claims apply to the [reader's restricted ELF subset](../verification/RelrElf.lean).
Parsing alone gives no guarantee that the packed payload is canonical,
or that an arbitrary source program intended these relocations.

## From a manifest to a checkpoint

For [Metadata.checkpoint](../verification/RelrParsedHistory.lean), the
ELF64 audit must accept in strict mode with RELR present. This establishes
all of the following without assuming a cached directory or a layout.

1. A fresh lookup for each key lands on the physical value slot for that
   key. The virtual slot is the dynamic segment address plus the slot's
   offset within that segment. The lookup accounts for the eight bytes
   between a row's key and its value.
2. Each application word fits in a mapped span and avoids the directory.
   The field intervals and tag values are pairwise disjoint. The proof
   uses actual address translation to rule out aliasing between a virtual
   application field and a dynamic value.
3. Every decoded site is even and in range. The checked incremental read
   succeeds. The canonical packed table plus its inferred number of
   padding words reproduces the original bytes exactly. Reading all
   application words from the file supplies the initial memory.

[Metadata.signed_records](../verification/RelrParsedRecords.lean) connects
that state to the MIR-derived reader. The returned records are exactly
the manifest's implicit fields, in order, with symbol zero and the
requested relocation kind. The addends are the signed interpretations
of the original 64-bit words. The same module proves what happens to
missing tables and incrementally unreadable payloads on a successful
metadata parse, even without a manifest.

[Metadata.dual_exact](../verification/RelrParsedDual.lean) additionally
requires a RELA table. It recovers every offset and explicit addend,
proves that re-encoding the rows reproduces the exact physical RELA
bytes, and derives both initial safety predicates for the
[mixed edit model](../verification/RelrDual.lean). A zero-length table
with all three tags is distinct from an absent table. The count may
legally describe a shorter prefix, so the rebuild model's stronger
exact-count condition remains explicit.

## Forgetting the metadata between edits

[Restart.history](../verification/RelrParsedRestart.lean) models a caller
that retains only a finite byte array and the field addresses between
edits. Before each attempt it reads the ELF64 program header offset and
count, rebuilds the segment list, finds PT_DYNAMIC, scans both pairs of
tags, recovers the virtual slot addresses and opens the two payloads.
It then prepares the MIR-based patch and dispatches the queue. Each
attempt materializes a new byte array, including a refusal. The proof
shows that all values fit in a byte, that the length stays fixed, and
that converting back to a byte-addressed file yields the exact predicted
file at every address. The final image also passes this restart procedure.

This covers arbitrary admissible patch histories and all permitted
schedules. The caller must keep forecast writes outside the ELF header
and program header array. That check depends only on the predicted write
intervals. The proof permits section metadata to change. It applies to
both the normalized queue and the payload-first rebuild queue, which
also updates DT_RELACOUNT when the count slot exists.

[Restart.reparse_tags](../verification/RelrParsedTags.lean) proves a
stronger frame for the entire dynamic directory. For either queue,
the only writes inside it are complete value-slot updates at DT_RELR,
DT_RELRSZ, DT_RELA and DT_RELASZ, plus the optional rebuild count.
Every other directory byte survives, including data past DT_NULL.
The executable tag parser succeeds on the resulting byte array and
returns the identical key sequence. This result needs no separate
directory write guard.

The restart interpreter reads only the metadata needed by replacement.
It assumes the original ELF64 class and the same field universe across
edits. A full source audit of the final binary would also need a new
source manifest and validation of unrelated ELF structures. Allocation,
operating system I/O, and the implementation of the parallel executor
remain outside these theorems.
