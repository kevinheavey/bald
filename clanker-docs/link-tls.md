# x86-64 TLS in the Lean reference linker

## Local-exec access

The static front end selects the [runtime image builder](../verification/LinkReferenceRuntimeImage.lean)
when an object or archive contains SHF_TLS or STT_TLS. Use `--runtime`
to request that builder explicitly. It uses the same archive ordering,
symbol resolution, section GC and byte writer as the ordinary reference
link. Use `--check` with the same inputs to validate its directory and
live fields. The alternate-layout audits do not yet handle runtime images.

[The TLS planner](../verification/LinkReferenceTls.lean) places live
`.tdata` contributions before `.tbss`, preserving input order within
each group. It aligns each contribution within a single writable load.
The [shared section walk](dyn-tls-layout.md) derives PT_TLS and the
variant-II thread pointer. A module containing only NOBITS has zero file
size. If GC removes every TLS contribution there is no PT_TLS.

The executable publishes STT_TLS values relative to the start of the
template. For R_X86_64_TPOFF32 and R_X86_64_TPOFF64, the field is the
template address of the winning definition plus the signed addend minus
the rounded thread pointer. The signed writer rejects a 32-bit overflow.
Size relocations retain the symbol size. TLS declarations must agree
with the selected definition. A declaration of `_GLOBAL_OFFSET_TABLE_`
from GNU as needs no definition when local-exec code has no GOT use.

[The proofs](../verification/LinkReferenceTlsProofs.lean) establish
packing order, alignment relative to the block, separation, linear file
placement and zero fill. For a lowered live field, `local_exec` reads the
emitted bytes and establishes the address obtained by adding a thread's
TP, modulo 2^64. `Runtime.Image.correct` establishes the planned directory
and field contract. `Runtime.link_correct` proves that a successful
runtime link passes the checker. These results do not prove the runtime
input decoder, the kernel or the machine code that installs FS.

## Reproduction

Use the toolchain and build commands in [link-reference](link-reference.md).
Run from the repository root, omitting `--bald` for a GNU ld comparison alone.

```sh
python3 verification/link_reference_tls.py "$LEAN_PATH/LinkReferenceMain" --bald target/debug/bald-elf
```

The [replay](../verification/link_reference_tls.py) supplies its own
freestanding startup. It reads AT_PHDR and AT_PHNUM from the Linux
auxiliary vector, copies the template into two fresh zeroed blocks and
switches FS using arch_prctl. Calling the same function on the first,
second and first block checks isolation and persistence. A bare static
kernel entry still has to install its own thread pointer.

The matrix covers separate definitions, archive extraction, local
symbols, zero-only and initialized-only blocks, page alignment and GC.
It checks TLS symbol values, both offset widths and signed addends.
Negative controls change the emitted header, template, symbol and
relocation bytes, and exercise invalid input types, offsets and overflow.
