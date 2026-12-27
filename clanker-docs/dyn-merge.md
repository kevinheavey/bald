# From ET_REL sections to packed output sections

[DynMerge](../verification/DynMerge.lean) and
[DynMergeImage](../verification/DynMergeImage.lean) address the decisions
before output address assignment. For an ordinary bin, the input files
determine the contributions, order, offsets, sizes, alignment and expected
file contents. The checker separately reads the resulting ELF file.
[DynMergePool](../verification/DynMergePool.lean) handles script blocks
that coalesce repeated constants and strings.

## From rules to byte ranges

* `first` characterizes the winning script claim by a decomposition of
  the rule list. Every earlier rule must miss. `discard` identifies a
  winning claim without an output. Exact and prefix patterns use ELF
  byte strings. With no script, the model uses the default name table
  and GNU text groups, with separate LLD naming decisions.
* `partition` and `complete` prove permutation of the contributions,
  preserving occurrence counts even with equal names. The key list has
  no duplicates. `members` gives both directions of membership in a bin.
  `bins_ordered` proves nondecreasing script positions or section ranks.
  `ordered` applies to total transitive comparators. `ties` proves
  preservation of original order on equal-key inputs. For the concrete
  name and alignment combinations the image checker additionally requires
  pairwise order on every accepted bin.
* `aligned` proves each offset is the least aligned offset above the
  previous end. `reserve` proves that incremental code slots have room
  for their payloads. `extent` and `disjoint` show that the live ranges fit
  in the output and cannot overlap. The checked width conditions preclude
  64-bit cursor wrap. `maximum` and `rebasing` connect the maximum alignment
  to the final address of every contribution.
* `positioned` uses [DynPlace](../verification/DynPlace.lean) on a
  successful placement walk. For a derived section appearing in that
  walk, it proves input address alignment, the upper address bound and,
  for file-backed sections, the address-to-file relation and file bound.
  It assumes the walk includes the supplied section and the supplied
  choice of RELRO status.
* `byte_count` proves the predicted bin accounts for every byte,
  including padding. The x86-64 projection uses GNU multi-byte NOPs or
  LLD trap bytes, except in fall-through init and fini fragments. An
  input shortened by one byte can leave every later offset unchanged.
  Checking the filler catches this case when the displaced byte differs
  from the required padding.
* `verified` ties success to the parsed input sections, derived decisions,
  exact sequence of ordinary output names and a check for every bin.
  `publication` and `exactPayload` recover section fields, disjoint
  ranges, original input bytes and equality of the entire file-backed
  payload. GNU mode reports the maximum TLS alignment on the first TLS
  section. For built-in GNU x86-64 layout `tail_space` accounts for
  the final zero-fill padding to a machine word using the output
  section address.

## Coalesced entries

The script block proof models the first-copy rule and the reverse-text
walk of [script merging](../crates/bald-layout-script-merge/src/lib.rs).
The walk considers each distinct entry once. A suffix can point to an
already kept whole string. `owners` proves uniqueness of emitted entries
and coverage of the distinct inputs. `suffix` proves the owner is retained
and contains the requested suffix. `recovery` proves that every original
entry can be read back at its computed offset, including duplicate and
empty strings. This class uses byte alignment. [The sharded pool](dyn-shard.md)
handles aligned entries outside scripts and states the requirement on
the default direct table’s hash pairs and lengths.

## Production correspondence and replay

Aeneas checks the [section contract](../verification/DynMergeRust.lean)
against the production code in two ways.

* [Functional proofs](../verification/aeneas/DynMergeRefines.lean) cover
  the dot boundary in section names, trap padding, and the actual call
  from slot selection through the incremental growth calculation.
  [The slot proof](../verification/aeneas/DynSlotRefines.lean) includes
  zero, the final half rung and the unpadded fallback for oversized
  requests. The proofs quantify over byte slices and machine integers.
* [The control manifest](../verification/aeneas/control/merge.txt)
  selects bodies, closures and constants from six crates, which Lean
  evaluates with the extracted literals and successors.
  [The lookup checks](../verification/aeneas/control/MergeLookup.lean)
  follow placement calls and default aliases. [FoldedNames](../verification/aeneas/FoldedNames.lean)
  proves the destructor and constructor array type overrides.
  [Packing checks](../verification/aeneas/control/MergePacking.lean)
  read the padding table, compare ordering paths and prove the two
  cursor expressions on successful arithmetic.
* [OutputNames](../verification/aeneas/OutputNames.lean) proves for every
  name that `Rust.canonical` is the translated `output_name`.
  [RankNames](../verification/aeneas/RankNames.lean) proves for every
  name, all flags and every type that `Rust.rank` is the translated
  `section_rank`.

These checks trust rustc, Charon, Aeneas and the relevant standard library
models. The control checks treat external decisions and the success of slice accesses as
inputs. Changes to any selected graph or operand table require review.
The suite also changes byte constants, aliases, lookup branches,
arithmetic operations and slot thresholds and requires the checks to fail.

[The production probe](../verification/dyn_merge_probe.rs) directly
calls the name mapper, rank computation, slot rule, section comparator
and x86-64 code filler. [The Lean replay](../verification/DynMergeReplay.lean)
compares 1,284 answers, including non-UTF-8 names, name boundaries,
incompatible section types and arithmetic near the last slot rung.

The [link harness](../verification/dyn_merge_native.py) builds 32
static and shared GNU and LLD links with one, two, three and six input
files. They use built-in order or a custom script with first-match
routing, discard, repeated output names and nested name and alignment
sorts. Checks cover 1,296 contributions and 352 deliberate changes.
Twelve additional shared links check script merge blocks at two
optimization levels, covering 228 symbol values and 72 corruptions.

The checked ordinary file domain is x86-64 nonempty allocated PROGBITS
and NOBITS with SHF_EXCLUDE and SHF_MERGE clear. Input payloads are
unrelocated and uncompressed. The replay supplies a normalized claim
list generated with the script. General script parsing, expressions,
arbitrary glob syntax, profile ordering, legacy CRT files, target-specific
special sections, discarded groups, synthetic payloads mixed into
ordinary sections and the parallel chunk implementation are outside
this equivalence. See the separate [script interpreter](dyn-script.md)
and [parallel packing model](dyn-shard.md). The placement theorem allows extra sections in its
walk. The ordinary linked fixtures check real section addresses for
alignment and use separate checks for whole-file placement.

With the modules compiled on LEAN_PATH, run the following from the
repository root.

```sh
scripts/check-aeneas.sh /path/to/aeneas
python3 verification/dyn_merge_native.py --linker target/debug/bald-elf
```
