# The Rust link validator (removed)

Until 23 December 2026, `bald-validate` and some twenty companion crates checked finished
x86-64 links in Rust. They read the command, the inputs and the output, and never ran the linker
or trusted its caches. [Lean checkers](system-link.md#comparing-other-linkers) do this now, and theorems back
what they accept. `1373bc11a8` is the last commit with the Rust crates and their plan, pilot report and contract.

## What still runs

| Check | Now |
| --- | --- |
| A link that was recorded | [`LinkReferenceCaptureMain`](link-capture.md) |
| A link from its command and files | [`LinkReferenceCompare`](system-link.md#comparing-other-linkers) |
| Build IDs, debug information, symbol tables, `--emit-relocs`, `-r` | [`SystemLinkCompareDebugMain`](link-debug-check.md) |
| Real programs, edits and generated histories | [The same scripts](../scripts/validator-corpus.md), fuzzers and workflows, with the Lean checkers |
| Recording a link | [`bald-validate-capture`](../crates/bald-validate-capture/README.md), in Rust |
| Resolution choices of link-time optimization | [`bald-validate-lto`](../crates/bald-validate-lto/README.md), in Rust |
| PDB files | [`bald-validate-pdb`](../crates/bald-validate-pdb/README.md), in Rust |

## What it found

- An incremental link kept a stale call to a function that had moved (`3cfb355188`). The symbol table named the new address.
- After TLS data grew, initialized data overlapped and a section lost its alignment (`204637fdff`, `615b1e9e73`).
- A moved function was exported with its new size at its old address, beyond the end of `.text`.
  Bald now exports the size of the jump.
- `--build-id=fast` could miss a change. In one program an exit status changed from 11 to 29, and both files had the ID
  `d870eb49e5865c9f`. The first word of the hash used `h0` twice, and the two uses canceled. The other two words also lost
  a few bits. Now each word depends on every accumulator and the length (`elf_options_output/fast_build_ids.rs`).

## The seven Mold workloads

The Rust validator verified Bald's links of all seven on 15 and 18 December, and rejected each after one byte of its
startup object changed. The largest, Chrome, had 1.5 million sections and 16 million relocations.

**Lean accepts Bald's links of all seven too, within 16 GB.** On four cores of a cloud machine, `LinkReferenceCompare` took:

| Workload | References | Sections | Time | Memory |
| --- | --- | --- | --- | --- |
| Firefox release | 4.1 million | 0.5 million | 63 s | 2.6 GB |
| Godot release | 4.0 million | 0.1 million | 44 s | 1.9 GB |
| Clang release | 3.3 million | 0.2 million | 57 s | 2.3 GB |
| Clang debug | 7.5 million | 0.8 million | 221 s | 12.9 GB |
| Firefox debug | 13.1 million | 2.2 million | 299 s | 13.6 GB |
| ClickHouse release | 13.1 million | 1.6 million | 223 s | 9.6 GB |
| Chrome release | 17.2 million | 1.4 million | 380 s | 10.1 GB |

Each was compared again after one byte of `Scrt1.o` or `crti.o` changed, and each was rejected there. The first three also
passed [the corpus script](../scripts/validator-corpus.md), which records the link and replays it. At the time, replay kept all recorded files in
memory. Firefox debug has 6.5 GB of inputs and ran out of memory that way. Clang debug has 19 GB.
[Replay now reads inputs on demand](link-capture.md#measuring-peak-memory). Both debug captures still need measurements.
The plain comparison forgets each file once
it is read, and only reads [the loaded part](../verification/SystemLinkComparePart.lean) of the output.

They also showed that the checker rejected correct files. Chrome has compact relocations, a table whose pieces have
different flags, and folded sections that have to be kept. ClickHouse has `--wrap` and a table in the order of its functions. Bald orders
some constructors of Godot [by its own rule](output-order-policy.md#requirements).

For a debug link of Bald with 4.4 million references, the time fell from 260 to 117 s and the memory from 12.7 to 7.0 GB. Rust took
19 s and 3.7 GB (but wrongly rejected this file).

## What is no longer rejected

Before each crate was deleted, the files that its tests damaged were given to the Lean checkers.
They still reject everything that a program or its loader could notice, except for the last list below.

**Changes that do no harm.** Lean follows references from the entry point and the exports, so it accepts changes to:

- sections that nothing reaches, with their unwind records; padding; spare and retired space
- words that the loader overwrites, and lazy PLT code when binding is eager
- which of several equal functions a call uses
- the type and visibility of a symbol where no loader reads them, parents of versions, and the weak flag of a version need
- `DT_RELACOUNT`, `DT_DEBUG`, the flags of `PT_GNU_RELRO` and `PT_GNU_EH_FRAME`, the ISA property and `SHF_LINK_ORDER`

It also does not notice that `--no-relax` or an address in a placement script was ignored, or that garbage collection kept too much.
Each such program still works.

**Partly lost.**

- The LTO check no longer reads the sizes and limits of the native output. The Lean comparison covers its content.
- The Rust validator could compare an image with the one before it, to explain old bytes. Lean judges
  each link alone, so it accepts any old bytes that nothing reaches.
- One long process that checked hundreds of links measured memory growth. The workflow for it never ran, and it is gone.

**Now unsupported (exit status 2).** [Zstd debug sections](link-debug-check.md#compressed-debug-information) with dictionary IDs or checksums, [stripped relocation records](link-debug-check.md#stripping-while-keeping-records) without independent placement evidence,
[active x86-64 REL tables](system-link.md#comparing-other-linkers), and [library script assertions](link-reference.md) that need symbol or layout information.
The comparison and meaning checkers can evaluate closed arithmetic and logical conditions, including in included files.

**DTPOFF without a local-dynamic access.** The comparison and the whole-link statement now check
both widths in x86-64 code. Without an explicit module base, the first offset to a definition in the file
chooses one base for the section. After subtracting the addend and the symbol's offset in its input section,
a block-relative field gives an offset inside `PT_TLS`. A thread-pointer-relative field gives a negative distance.
Every field must reach its own definition from that base. Data and shared objects keep block-relative offsets.
[The test](../verification/system_link_dtpoff.py) runs both conventions with two thread blocks and checks
changes to the offsets, symbol and module. The comparison does not trace how arbitrary code obtains a base
register when there is no TLS access that supplies it.

**Other former rejections.**
Lean accepted a small example of each other kind that was once listed here: a GNU common symbol that pulls in an archive member,
a GNU ld script without `ENTRY`, an `--emit-relocs` section that was folded, a named LLD section with mixed flags, and
a static program that does not apply its own IFUNC relocations.
