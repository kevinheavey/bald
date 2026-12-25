# From GOT insertion to dynamic relocation stores

[The repeated-use extension](dyn-tls-use.md) covers multiple accesses to
the same imported TLS symbol and distinguishes name, slot and row order.

[DynFlow](../verification/DynFlow.lean) starts before the constructor
choices in [DynEmit](dyn-emit.md). It checks the x86-64 writer's decisions
about whether a GOT entry needs a record, which records it needs, and which
table owns them. The TLS stream proof covers arbitrary finite lists.
The other writer proofs check specific decisions listed below.

## What Lean proves

* `indexedSafe` starts with an empty GOT and a sequence of
  `GotTable::add` offers under a fixed indexing mode. Dense lookup,
  occupancy and sparse vacancy results are inputs. Even for arbitrary
  lookup results, when the indexed-address shortcut fires, no TLS entry
  was appended. `allocatedRefines` uses this result to justify skipping
  the scan. Manually constructed tables need the invariant explicitly.
* `selected` compares the writer decision model against a separate
  TLS policy. The expression handles global versus local targets,
  interposability, loader availability, shared objects, lld compatibility,
  the optional descriptor layout, PLT versus data passes, and missing
  addend map entries. The policy permits two records for one general
  dynamic slot. `stream` preserves order, multiplicity and every record
  preceding an error.
* `span_exact` characterizes the contiguous initial-exec fast path,
  including word width, target visibility, entry kind and offset at each
  ordinal. `routing` checks the 64-entry threshold, fallback, size
  overflow, end offset overflow and capacity. `preflight` proves that
  out-of-range fast writes fail before the first record. `fast_exact`
  proves equality of all byte stores with the general writer for eligible
  tables when address additions fit.
* `destination` calculates the generic writer's complete-record prefix
  before a slice or cursor assertion would fail. `fullStores` discharges
  this check for sufficient capacity. This distinction matters when only
  the first word of a general dynamic pair can be published.
* `publication` connects the chosen TLS path to the loader through
  `Emit.emittedEffects`. For each row in the policy's stream, it identifies
  the corresponding cell, biased address, lowered action and content
  across call histories. It assumes an accepted runtime group, a mapped
  table with enough space, representable fields, successful execution
  and agreement of the final file range with the projected stores after
  any disjoint writes.
* `dispatch` checks the import and TLS call sequence and error exits for
  the ordinary and input-only dynamic writers. `pltStart` checks the
  separate descriptor pass. `importPolicy`, `indexChoice` and
  `importFields` cover ordinary and addended imports, missing slots,
  the two reserved global IDs, and the GLOB_DAT and symbolic row fields.
  `copyOrder` proves the primary and alias filters, alias address selection
  and record order for successful writes. The MIR checker separately
  verifies that a nonduplicate COPY with address zero returns an error
  before the writer emits its record.
  `ipltPartition` proves the ordinary IPLT and dynamic
  resolver-table writers cannot both claim the same allocation.
  `markedSlot` checks classic and IBT PLT addends. `hookOrder` checks
  optional lifecycle tag order.

## How the check works

Run `scripts/check-aeneas.sh /path/to/aeneas`. The
[manifest](../verification/aeneas/control/flow.txt) extends the writer
selection in [emit.txt](../verification/aeneas/control/emit.txt).
The checks compare the [Lean model](../verification/DynFlowMir.lean)
with the normal successors and typed writes exported by Aeneas.

* [GotFlow](../verification/aeneas/control/GotFlow.lean) checks dense and
  sparse insertion, addend lookup and the symbolic fast path predicates.
* [FlowSlots](../verification/aeneas/control/FlowSlots.lean) follows the
  fast path, its failure exits and the ordinary loop with the place of each
  relocation. [TlsRecords](../verification/aeneas/TlsRecords.lean) proves which ones an entry gets.
* [Flow](../verification/aeneas/control/Flow.lean) checks dispatch,
  import and COPY selection and IFUNC placement. The GLOB_DAT, symbolic record and PLT offset equations hold for
  arbitrary operands under the successful arithmetic model.

The checks reverse branch successors and change typed operands, including
record widths and symbol sentinels. The mutations run
after extraction, independently of the source fingerprints.
With the standalone Lean modules on `LEAN_PATH`, run
`python3 verification/dyn_flow_native.py`. The repository proof script
builds these modules and runs the comparison. It compares a
[compiled production probe](../verification/dyn_flow_probe.rs)
with [Lean replay](../verification/DynFlowReplay.lean) on 115 configurations.
The comparison includes the full output buffer and guard bytes, status,
indexed shortcut, and the caller-visible cursor where present. Cases include
the 63/64/65-entry boundary, mixed and addended tables, dense and sparse
storage, duplicate offers, both TLS passes, dynamic and input-only writers,
COPY aliases, IFUNC placement and both preflight failures and generic
short-buffer panics. The probe catches unwinding only for the two deliberate
generic destination failures.

## Trust boundary

The Rust compiler, Charon, Aeneas, association of locals with layout
inputs and operations, standard library contracts and POD byte order remain
trusted. The projection checks branch behavior conditional on supplied GOT
offsets, resolver and symbol values, flag bytes, table lookups and allocation
choices. It does not verify the entire linker that produced those inputs.
The indexed insertion theorem concerns the fixed-namespace insertion pass.
Other mutation APIs and general hash table implementations are outside it.
The x86-64 projection omits the i386 negated slot and AArch64 authenticated
slots. It assumes valid references, representable Rust arguments, normal
arithmetic and valid indexing except for the destination failures modeled
above. For the standalone `publication` theorem, file agreement and the foreign machine code called
by the loader remain separate obligations. Native comparison supplies
finite evidence at those implementation boundaries.

## Building the final byte array

[DynFlowFile](../verification/DynFlowFile.lean) discharges the file agreement
premise of `publication` for the checked writer pipeline. `batchExact` proves
that in-bounds updates to a Lean `ByteArray` implement the abstract store
queue at every byte, including writes to the same offset. `batchTotal` proves
that valid ranges and byte values suffice for the operation to succeed.

`link` executes prior writes, the selected relocation writer and subsequent
writes. It rejects a subsequent write intersecting the relocation run and
parses the completed byte array with `Mixed.image`. The dynamic directory
must advertise the correct table, starting ordinal and extent.
`linkedPublication` derives the loader effects directly from this execution.
`certifiedFile` also compares the entire reconstructed byte array with the
supplied file, parses dependencies and runs the mixed runtime checker. Its
only premise is that the executable checker returned the stated result.
It proves that the root byte array is the file supplied and that each
planned TLS record has the specified action and content for every history.

After compiling the Lean modules, run
`python3 verification/dyn_flow_file.py --linker target/debug/bald-elf`
on x86-64 Linux with GNU binutils and glibc. [The driver](../verification/dyn_flow_file.py)
links three executables and three shared objects, with 263 TLS accesses in
total. It decodes RIP-relative GOT references in the linked instructions
and gets symbol indices from the dynamic symbol table. The chosen source
templates determine the access models. The [Lean replay](../verification/DynFlowFileReplay.lean)
starts with a zeroed file, copies the surrounding regions as independent
jobs and fills the TLS region with sentinel bytes before running the writer.
It regenerates every TLS record without using the original TLS relocation
bytes as inputs. It compares the completed file, including the unrelated
regions, with the linked file and checks the predicted runtime cells. The
driver separately runs each binary with glibc and checks every TLS value.

The fixtures include 63, 64 and 65 entry tables, mixed initial-exec and
descriptor accesses, eager and lazy DSOs, and a TLS run following a RELATIVE
record. Controls edit the site, type, symbol and addend, move the ordinal,
interfere with either end of the table and supply invalid writes. Shared
object controls exercise DF_STATIC_TLS, reject an unknown flag bit, require
TLS placement, and keep static TLS admission scoped to the mixed x86-64
reader. This check verifies the writer for supplied layout inputs. The
surrounding file regions are preserved fixture inputs. Classification of
arbitrary user programs into those inputs and generation of the unrelated
file regions remain separate obligations.

### Recovering the writer inputs

The Lean replay performs a second derivation before emitting records. It
parses an image whose TLS relocation region contains only sentinels. Given
the source name and instruction PC for each access, `tlsIndex` searches the
ELF reader's dynamic symbols. `tlsIndexSound` proves that the name identifies
exactly one index, that its class is global undefined TLS, and that its
name, type and section index have witnesses in the mapped string and symbol
tables. `referenceSound` proves that the seven instruction bytes are mapped
and executable and recovers the slot address from the signed RIP-relative
displacement. `referenceRecord` connects this address and symbol index to the
MIR-selected RELA fields for the data writer. The replay checks its derived
inputs against a separate section-based calculation and rejects an empty
name and a shifted PC at each site.

The source templates associate MOV with initial-exec and LEA with descriptor
access. These template facts and the PCs collected from the static symbol
table are external inputs. The check applies to those specific references.
General x86-64 program semantics remain outside this check.

## Starting with ET_REL input bytes

[DynFlowInput](../verification/DynFlowInput.lean) moves the reference check
back to the consumer's relocatable object. The [driver](../verification/dyn_flow_input.py)
passes directories containing the input object, linked consumer and linked
provider. The [Lean replay](../verification/DynFlowInputReplay.lean) reads
these binaries directly. It receives no trace, instruction PCs, access
models, symbol names, indices or GOT slots.

The reader checks the ELF64 identity, section bounds, entry sizes and the
links between `.rela.text`, `.text`, `.symtab` and `.strtab`. It decodes the
relocation records, undefined global TLS symbols, names, MOV or LEA operands
and descriptor calls. `exactInput` proves that expanding the recovered
uses reconstructs every input text relocation in order, including its
symbol index and addend. Each TLSDESC call must follow its address record
with the expected offset and symbol. `symbolInput` locates the exact
string and instruction bytes used by the decoder.

For this layout, imported names occupy consecutive dynamic symbol indices
starting at one. `allocated` derives the index and GOT slot of every use
from its ordinal and the sizes of the preceding slots. `bounded` proves
each allocation fits the calculated GOT extent. In executables, Bald
relaxes descriptor uses to initial-exec. The checker reproduces the
LEA-to-MOV rewrite and two-byte NOP in place of the descriptor call. In
shared objects the descriptor pair occupies 16 bytes. `displacement`
proves the four-byte field and next-instruction address recover the
assigned slot for forward references within signed 32-bit reach.

The writer erases and rebuilds all of `.text`, `.got`, `.data`,
`.rela.dyn`, and the import prefixes of `.dynsym` and `.dynstr`, including
their null entries. It handles a preceding self-relative data pointer
when the input has that relocation. `independent` proves that, with fixed
section boundaries and remaining file bytes, arbitrary substitutions in
these six ranges cannot change any byte of the reconstruction. `provenance`
ties the source symbol's physical name and instruction to the unique
dynamic index, final opcode and GOT address. `publication` composes the
input relocation stream with `certifiedFile`, obtaining the full-file
comparison and a runtime cell and action for every input access.

Run `python3 verification/dyn_flow_input.py --linker target/debug/bald-elf`
after compiling `DynFlowInput`. Eight Bald links produce 401 text relocation
records, 333 assigned slots and 34 executable descriptor relaxations.
The replay rejects 192 edits to relocation records, source and dynamic
symbols and names, instruction bytes, slot contents and section metadata.

This stage checks a single x86-64 consumer object with one use per imported
TLS name and the tested MOV, LEA and call encodings. It requires the
descriptor call at the offset used by this instruction sequence and the
optional data pointer in the tested form. It checks layout for Bald's
default 4 KiB page alignment and executable or shared base addresses.
The section-header envelope, dynamic string table position and total
size, dynamic directory size, other symbols, remaining file contents and
linked provider are inputs. It validates the resulting file against these
conditions. It does not derive arbitrary section ordering, merge duplicate
uses or construct the provider from its inputs.
