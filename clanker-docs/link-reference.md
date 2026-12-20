# An executable static linker in Lean

[LinkReference.link](../verification/LinkReferenceInput.lean) takes ordered
object bytes, an optional archive and two options. It returns bytes of a
Linux x86-64 ELF executable or an error. It constructs the file from
scratch, including the entry point, program headers, symbol and string
tables, and section headers. No other linker, output file or placement
witness participates in construction.

## Run it

With Lean 4.36.0, Python 3.11+, GNU binutils and GCC on Linux x86-64,
start at the repository root.

```sh
export LEAN_PATH=$(mktemp -d)
(cd verification && python3 ../scripts/compile-lean.py --deps --exe LinkReferenceMain LinkReferenceProofs)
ref="$LEAN_PATH/LinkReferenceMain"
python3 verification/link_reference.py "$ref"
# Include production Bald when built.
cargo build --locked -p bald-elf --no-default-features
python3 verification/link_reference.py "$ref" --bald target/debug/bald-elf
```

For a direct link, supply a new output filename. Put the optional
`--gc-sections` then `--defsym=setting=N` before the objects. Only a
final GNU archive is accepted.

```sh
"$ref" -o fresh start.o functions.o
"$ref" --check fresh start.o functions.o
ld.bfd -static -o other start.o functions.o
"$ref" --audit other start.o functions.o
```

`--check` checks the reference directory and live bytes. It does not
compare unused padding. `--audit` recovers addresses from an unstripped
executable, then checks the actual load map, entry point, relocations
and ordinary bytes. Each contribution needs at least one unambiguous
surviving label. Local names can repeat across objects. The audit
recovers the base from other labels, then checks every repeated local
at its expected offset. Two weak definitions can leave a losing
section with no label. The constructor can still link it. The lower
level [verifyAt](../verification/LinkReferenceSpec.lean) accepts an
explicit placement witness, independently of symbol table recovery.

## The claims

* [link_complete](../verification/LinkReferenceInput.lean) characterizes
  success by input acceptance and [Buildable](../verification/LinkReferenceBuild.lean).
  These conditions concern symbol resolution, placement coverage,
  representability, bounds and separation of the required writes. They
  do not assume a successful run or an accepted output.
* [linked](../verification/LinkReferenceSpec.lean) proves the resulting
  file meets the shared contract `Implements`. The proof reads the actual
  program headers and entry address. Every initialized contribution has a
  file and virtual address in the same load with appropriate permissions
  and alignment. Loads are separated at page boundaries. Contributions
  occupy distinct memory ranges, including uninitialized objects. The entry lies
  inside executable file bytes. The canonical layout has a read-only
  header load, one load per contribution and a non-executable stack.
* [link_loaded](../verification/LinkReferenceRuntime.lean) reads the
  bytes back by virtual address through the [loader model](../verification/RelrMapping.lean).
  Every live field maps to its prescribed bytes. The same conclusion
  follows for each successfully audited image from `loaded`.
  `zero_loaded` proves that each byte in a NOBITS contribution reads as
  zero and has no file offset. A 2 MiB BSS fixture fits in a file under
  64 KiB. Redirecting an unrelated zero-initialized symbol into its
  storage causes the alternate-layout audit to reject the image.
* [LinkReferenceNames](../verification/LinkReferenceNames.lean) proves
  injectivity for global byte names and file-qualified local symbol
  indices, including unnamed section symbols. Their numeric keys occupy
  disjoint ranges. Local symbols never enter the archive index.
* [emit_correct](../verification/LinkReference.lean) connects a concrete
  byte-array writer and folded symbol lookup to the independent
  first-strong-or-first-weak specification. The checker reads the
  designated fields of a supplied file. `verifyAt_iff` and `check_iff`
  prove both directions of the checks.
* [audited_link](../verification/LinkReferenceSpec.lean) relates a
  successful link and an accepted external executable. Every live
  resolved use targets the same winning input definition at the
  corresponding address. Ordinary bytes and normalized observations
  agree. At equal placements every field agrees byte for byte.
* [revision_agrees](../verification/LinkReferenceAgreement.lean) allows
  an arbitrary prior state, proposed placement and supplemental cache.
  With a successful reference build as the fallback, the incremental
  [binding and repair model](../verification/LinkBindingRepair.lean)
  succeeds, returns reusable cache entries and agrees on the live fields.
  This result concerns the modeled step. The [Rust proofs](aeneas.md)
  cover specific translated functions and their stated assumptions.

## Scope

The input profile covers regular ELF64 little-endian relocatables,
nonempty ordinary `.text`, `.rodata`, `.data` PROGBITS contributions,
`.bss` NOBITS and dotted subsections, local and section-symbol references,
default-visible global and weak references,
COMDAT, optional section GC, and x86-64 RELA types 64, PC32, PLT32,
PC64, 32 and 32S. It requires a defined `_start`, resolved live
references, alignment dividing 4096 and an ELF program table fitting
in 65536 bytes. With GC each group can have at most one nonempty
allocated member. The optional archive uses the checked
[GNU index reader](../verification/LinkAr.lean).

The shared reader and the translation from ELF records into modeled
source sites are part of the specification boundary. Proving a file
implements that source does not prove that the reader implements the
entire ELF ABI, that a Linux kernel executes it correctly, or that all
outputs of the native linker meet the contract. Program execution,
comparison with Bald and GNU ld, and damage controls test those
boundaries. Dynamic linking, scripts, unwind processing, TLS and
architecture-specific relaxations have separate contracts. The
[history checker](link-certificate.md) still covers behaviors such
as retained entries and publication that a fresh link cannot exercise.

The CI proof runner compiles the results with warnings as errors.
[LinkReferenceProofs](../verification/LinkReferenceProofs.lean) traverses
the dependencies and rejects axioms outside Lean's standard three.
`scripts/check-relr-proof.sh --images` also runs the differential cases.
