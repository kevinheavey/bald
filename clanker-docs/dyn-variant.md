# GNU TLS descriptors and omitted x86-64 PLT sections

## Two relocation tables

[DynVariantTls](../verification/DynVariantTls.lean) extends the repeated
TLS use scan to GNU shared links. An initial-exec use of a name changes
all its descriptor uses into initial-exec accesses. The surviving
descriptors occupy the suffix of `.rela.plt`, following all JUMP_SLOT
entries, in both binding modes. The TPOFF64 entries go into `.rela.dyn`.
Lazy binding places descriptor pairs after the reserved and jump words
in `.got.plt`. Immediate binding puts them in `.got`. The proofs cover
arbitrary use lists, duplicate names, slot separation, index selection
and the two filters applied by the relocation writer.

[DynVariantImage](../verification/DynVariantImage.lean) reads the TLS
object, checks section geometry and the lazy resolver tags, erases the
affected bytes and rebuilds them. The rebuilt areas include the TLS
import prefixes, source instructions, optional self-relative data word,
GOTs, both RELA tables and the classic PLT with its optional descriptor
trampoline. The check runs for each present table with the other one
already written. For a successful check, `publication` connects every
source use in the selected table to its dynamic index, instruction
encoding, lowered action and runtime cell through arbitrary binding
histories.

This checker uses the single text section and canonical access patterns
of the repeated TLS reader. It accepts a supplied number of ordinary
PLT calls appended in a separate object. The replay checks their
PLT32 inputs, distinct names, consecutive dynamic indices after the TLS
imports, physical PLT bundles and encoded call targets. The TLS theorem
uses the count and consecutive indices as inputs. The DSO bodies and
the rest of the ELF envelope are supplied. The TLS accesses are exercised
with glibc. The appended calls are unreachable.

## Retpolines and combined IBT

[DynVariantPlt](../verification/DynVariantPlt.lean) uses the [scratch
copy model](../verification/DynScratch.lean) for lazy and immediate
retpolines and combined IBT. Each of the three output roles can be
NOBITS. For distinct roles, sufficient backing for live writes and
disjoint live ranges, `stored` proves exact physical header, entry,
slot and relocation bytes for arbitrary symbol lists. `dispatch`
reads the header and entry back from that file and proves the
destination and resolver stack under displacement and index bounds.
This uses the existing thunk semantics and a supplied runtime memory.
A missing code section has no such execution claim. Aliased roles retain
ordered overwrite semantics, with native comparisons for every partition.

The x86-64 layout builder chooses split IBT. Bald's writer for combined IBT had no
caller and is gone (135aa9ab4ff). The model still has that form, but nothing compares it. The
[Rust probe](../verification/dyn_variant_probe.rs) exercises both retpolines, checks 72 invalid ranges
for unchanged output on failure and provides 480 whole buffers for Lean
comparison. The 16 retpoline CLI links use every omission mask in both
binding modes. All 72 tested changes to backed sections fail.

## Reproduction

With the proof dependencies on LEAN_PATH and the linker built, run

```sh
python3 verification/dyn_variant.py --linker target/debug/bald-elf
```

The default GNU matrix has 16 links, 336 input relocations, 200 uses,
40 descriptors, 60 TPOFF64 entries and 16 JUMP_SLOT entries. All 212
object, output and binding changes and 16 additional PLT32 changes fail. Add `--stress` to expand the
largest TLS family to 65 names, giving 584 uses. The replay exercises
production ELF outputs and the actual Rust writer. It relies on the
correspondence of the modeled byte formulas to the writer for other
inputs.
