# Random PE links with unusual options

[`fuzz-options-pe`](../crates/bald-test-support-fuzz/examples/fuzz-options-pe.rs) writes random COFF
objects for x64, ARM64 and i386 and links them with random `lld-link` options, with Bald and
the pinned LLD. It is stream 59 of the [Lean linker roadmap](lean-linker-roadmap.md#streams-57-to-65-hunt-for-bugs-in-bald).

The Lean [image](link-pe-image.md) and [runtime](pe-runtime.md) checkers must accept both files. The two
must then agree on everything that does not depend on layout. Every section holds a
numbered item, so the program can find each one in an image without symbols.

```sh
cd verification && LEAN_PATH=/tmp/lean python3 ../scripts/compile-lean.py --deps \
    --exe=PeLinkRuntimeReplay --exe=PeLinkImageReplay PeLinkImageRuntime && cd ..
cargo build --profile ci-test -p bald-pe --no-default-features
cargo build --profile ci-test -p bald-test-support-fuzz --example fuzz-options-pe
target/ci-test/examples/fuzz-options-pe 600 1 --bald target/ci-test/bald-pe \
    --work /tmp/options --checker /tmp/lean/PeLinkRuntimeReplay
```

This runs for 600 seconds from seed 1, on one core. Give each core its own seed and
directory. The directory keeps the inputs of each finding, and `manifest.json`
there has the command. `--seed N --seeds 1` repeats one. The other `fuzz-*-pe` programs take
`--checker` too. CI runs [a few hundred fixed seeds](../verification/pe_link_options.py) in the `formats` job.

## What it covers

| Part | Variants |
| --- | --- |
| Objects | Ordinary and big headers, every COMDAT selection, copies in several objects, associative sections, weak externals of each kind, common, zero and absolute symbols, long section names, `$` order, alignment up to 8192 |
| Near limits | 65,534 to 65,536 relocations in a section, more than 65,279 sections in an object, 48 MiB of zeros |
| References | Every relocation that names an address, a section or a thread-local, to items, imports, thunks and `__ImageBase` |
| Runtime tables | Unwind records, TLS and its callbacks, load configuration, Control Flow Guard, SafeSEH, resources, manifests |
| Imports, exports | By name and ordinal, data, delayed; `/export`, `.def` files, directives, forwarders, `NONAME`, `PRIVATE` |
| Inputs | Objects, archives from two tools, `/wholearchive`, `/start-lib`, in random order |
| Options | About 80: header flags, `/opt`, `/merge`, `/section`, `/align`, `/filealign`, `/order`, `/debug`, `/lldmingw`, `/guard`, `/stub`, `/base`, `/force`, `/sectionlayout`, `/discard-section`, and Bald's incremental layout and thread count |

It does not run anything, read PDB files or cover ARM64EC and LTO.
[`fuzz-pdb-semantic-pe`](../scripts/README.md) reads PDB files.
[`pe_link_programs.py --vary`](pe-link-programs.md) links real C and C++ programs with
random options, GNU-style too, and runs them under Wine.

## What was run

On 23 December 2026, on four cores:

| Run | Links | Found |
| --- | ---: | --- |
| `fuzz-options-pe`, short runs while it was written | about 20,000 | The first four bugs below |
| Again, 40 minutes on two cores, with more options | 39,282 | `/discard-section` |
| Again, 40 minutes on four cores | 80,402 | A wrong copy of an exported symbol |
| Again, 45 minutes on four cores | 98,063 | `/includeoptional` |
| Again, 40 minutes on four cores | Not counted, as it was stopped early | The order of archive members |
| Again, 45 minutes on four cores | 104,910 | That order for a name both exported and optional |
| Again, 45 minutes on four cores | 103,851 | Nothing in Bald but a misleading message, described below |
| Small archives with random exports, fallbacks and optional names, only comparing the order, by a script not kept | 8,304 | Nothing, after the fixes |
| The nine other generators that take `--checker`, 5 minutes each | 11,884 | Nothing |
| Again, 2 minutes each | 5,116 | Clashing absolute symbols |
| `pe_link_programs.py --vary`, programs run under Wine | 1,760 | Nothing. One program hung once, but not in 400 more runs |
| Last, after all the fixes: `fuzz-options-pe`, 45 minutes on four cores | 94,099 | Nothing |
| The nine others, 5 minutes each | 12,554 | Nothing |
| `--vary`, now with ARM64 programs and the [meaning checker](pe-link-meaning.md) | 400 programs | Nothing in Bald. The script and the checker needed fixes |
| `--export-all-symbols` added to the programs of MinGW, comparing the exports with LLD's and GNU ld's, by a script not kept | 148 | Nothing |

## Bugs found in Bald

The first four have tests in [`coff_regressions.rs`](../crates/bald-pe/tests/coff_regressions.rs), the
others, but for the last, in [`lld_link_options.rs`](../crates/bald/tests/pe/lld_link_options.rs).

- A section aligned to 8192 bytes left a gap between output sections. Windows does not
  load such an image. The image's section alignment now rises to match.
- Common symbols were stored as zeros in the file if no input had a `.bss` section.
  A large uninitialized C array made the file as large.
- So was all zero storage in `.data` with `/delayload`, `/merge:.rdata=.data`
  or `/merge:X=.data`.
- With `/merge:.x=.new /merge:.rdata=.new`, the new section was read-only even if `.x`
  was writable, so the program would fault.
- `/discard-section` refused a link if an archive member had a global symbol in the discarded
  section, even if nothing used it.
- Archive members could load in another order than with lld-link if they were loaded for an export, a
  `/alternatename` fallback or `/includeoptional`. The order decides which copy of a symbol wins and
  the order of initializers.
  Of 16 combinations tried by hand, 12 were wrong.
- `/includeoptional:x` did not keep `x` in the image if `x`'s archive member was loaded for an export.
- Two objects that give an absolute symbol different values linked without an error if a later
  COMDAT that `/opt:ref` drops defines it too. The test is in
  [`weak_default_duplicates.rs`](../crates/bald/tests/pe_coff_links/weak_default_duplicates.rs).

A later fuzzer for `/export`, `/alternatename`, `/includeoptional` and `/entry` with LTO found the
last of these, tested in
[`export_library_fallbacks.rs`](../crates/bald/tests/pe_coff_links/export_library_fallbacks.rs):

- `/includeoptional` of a name that is also an export or the entry point loaded its member too late.
- An export could take the weak copy beside the entry point though a library had a strong one.
- LTO dropped a library member, with its initializers, if it removed the only use of it. Members
  loaded before code generation now stay, in their order.

## Where the two differ

The generator allows for these, and Bald is meant to behave as it does.

- LLD makes a merged section read-only if the first section by name is, even if a later one
  is writable. Bald may keep it writable, when the first is a table that it merges late.
- Sections merged into one can follow each other in another order, because Bald merges
  the tables it makes last.
- With `/largeaddressaware:no`, only Bald picks an image base below 2 GiB.
- With `/discard-section`, LLD forgets a dropped global symbol of an archive member even if an
  `/include` or a section that `/opt:ref` drops uses it. Bald reports it as undefined. Both do for
  other objects. Only LLD refuses an unused one in an associative COMDAT.
  If a dropped COMDAT of a `/wholearchive` library is used, LLD crashes or writes a wrong address, and
  Bald refuses with a misleading "duplicate symbol".
- LLD leaves thunks that load an import by ordinal out of the Control Flow Guard table.
- LLD loads the members of a `/start-lib` group depth first.
- With LTO, Bald may keep one more name in the symbol table and the map: a definition that only
  `/includeoptional` names, or a name in a cycle of `/alternatename` options.
- Only Bald writes unwind records for the ARM64 code that loads delayed DLLs.
- Both keep the unwind records of a function whose COMDAT lost to a larger copy, so the
  exception table has overlapping rows. Compilers use that selection only for data, and
  so does the generator.
