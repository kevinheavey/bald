# Restarting after sparse and full ELF updates

[Cold.checkpoint](../verification/RelrColdParse.lean) proves that execution
can stop at any edit boundary, discard the parsed image and the write
queue, and resume from the latest bytes. For a fixed policy the restarted
execution produces **the same final file** as an uninterrupted run.
The worker schedules on the two sides of the cut are independent. Both
the intermediate file and the final file pass the full ELF parser.
The theorem covers arbitrary finite histories and permits refusals.

The policy can inspect all the bytes at each step before deciding whether
to try in-place compaction. The physical RELA row order can therefore
vary with the policy. The [forecast](../verification/RelrDualHistory.lean)
fixes the entire report log across policies. Reversing the loader order
or changing the load address also preserves each slot's predicted
[observation](../verification/RelrObservations.lean). An unrelocated
slot returns the original word with zero visits. A relocated slot returns
its displacement from the runtime anchor with one visit.

## What crosses the restart boundary

The [cold interpreter](../verification/RelrColdRun.lean) accepts a byte
array, a list of application field addresses, a policy, a scheduler,
the starting index and requests. The index lets a policy distinguish
requests even when a refusal leaves the bytes unchanged.

1. Each attempt reads the ELF program headers and PT_DYNAMIC again,
   locates both table descriptions and reconstructs the virtual map.
   The [translated Rust image reader](relr-rust-decode.md) independently
   opens those bytes for the packed transaction.
2. The residual records feed the translated full writer. When the policy
   requests reuse and the existing table permits it, the sparse plan
   replaces only that part of the write queue. A failure at either table
   discards the tentative writes.
3. The scheduled store produces another finite byte array. The
   [simulation](../verification/RelrColdRun.lean) relates both this
   execution and the execution with a persistent map to the same
   ordered byte writes. The dynamic directory preserves all keys, its
   terminator and the bytes outside mutable value slots.
4. [Cold.publication](../verification/RelrCold.lean) includes a fresh
   reconstruction of the layout and snapshot, the exact relative count
   when present and the result of *any next packed transaction* with
   any caller-supplied prefix of writes.

## Why the full parser accepts again

It is possible for two specialized table readers to agree while a
structural parser would still reject the file. The stronger theorem
[Cold.publication_parsed](../verification/RelrColdParse.lean) proves
acceptance by the same executable `Elf.parse` used at the start.

* The [range proof](../verification/RelrColdRanges.lean) bounds the
  actual writes of either strategy, including donor records copied
  during a shrink. It derives header preservation from the initial
  field and directory locations and the two reservations of each
  request. No analysis of the eventual log is required from the caller.
* The [dynamic table proof](../verification/RelrColdTables.lean)
  reconciles the new directory lookup with the parser's association
  list. The new addresses and sizes map successfully. Entry strides
  survive, the relative count fits and either table may shrink to zero.
* The [residual loop proof](../verification/RelrColdUnpack.lean)
  decodes each 24-byte row in order from the new file, including the
  type and symbol check. Together with the RELR round trip it gives the
  exact physical action list returned by the parser.
* [Cold.observations](../verification/RelrColdParse.lean) relates the
  ordinary ELF observer on that parsed image to the logical prediction
  for any list of application sites, even in source order.

## Scope

The [mixed checkpoint](relr-pipeline.md) has both table tag sets, only
symbol-free x86-64 relative dynamic relocations, valid initial table
contents and either no count slot or the exact relative count. Fields,
mapping and directory location stay fixed. The file size plus 16 must
fit in 64 bits. The directory, field slots and table reservations must
avoid the ELF and program headers. Requests meet the mixed layout and
machine arithmetic bounds. These hypotheses allow an individual request
to fail admission.

The full parse conclusion covers dynamic loading metadata. It does not
require section headers or the static symbol table to survive, and it
does not revalidate arbitrary ELF sections. The restart boundary is
between completed attempts. Partial disk writes, crashes inside a
publication, filesystem durability, the Rayon implementation and the
[translation trust assumptions](relr-pipeline.md#crossing-the-rust-boundary)
remain outside this result.
