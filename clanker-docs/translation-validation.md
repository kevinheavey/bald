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

**They have not been run in Lean.** The Lean checker plans the whole link itself, which costs more. For a debug link of Bald
with 5.1 million relocations on four cores:

| Checker | Time | Memory |
| --- | --- | --- |
| Rust | 19 s | 3.7 GB |
| Lean | 270 s | 10.4 GB |

(The Rust validator was wrong about this file. It rejected it.) At this rate, the workloads with 11 to 16 million
relocations need well over 16 GB. The three with 3 to 4 million may fit. [The corpus script](../scripts/validator-corpus.md) can still run them on a larger machine.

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

**Now unsupported (exit status 2).** The contents of zstd debug sections, a PIE without an interpreter,
`-z retpolineplt`, `-z [no]dynamic-undefined-weak`, `--strip-all` with `--emit-relocs`,
SIZE relocations that the loader resolves, REL and CREL groups, and `INCLUDE` and `ASSERT` in a script found by `-l`.

**Rare correct files that Lean rejects.** `DTPOFF` in code without a local-dynamic access.
Lean accepted a small example of each other kind that was once listed here: a GNU common symbol that pulls in an archive member,
a GNU ld script without `ENTRY`, an `--emit-relocs` section that was folded, a named LLD section with mixed flags, and
a static program that does not apply its own IFUNC relocations.
