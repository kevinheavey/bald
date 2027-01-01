# Lean reference linker roadmap

Make the [executable Lean linker](link-reference.md) a drop-in replacement
for GNU ld and LLD on ELF, then prove that Bald produces the same observable
results. Pointing `gcc`, `g++` or `rustc` at it with their ordinary link
command should give a working program.

Then do the same for [PE/COFF, WebAssembly and Mach-O](#the-other-formats),
with a separate linker for each format on a shared core.

Drop-in use has these limits:

- **Behavior, not bytes.** Programs must run as they would with GNU ld or
  LLD. The layout may differ.
- **Simple before fast.** It must be fast enough to run on real test programs.
  Prefer simple code, and one general rule over a profile for each kind of input.
- **No option silently ignored if it matters.** Support options that affect
  the program. Accept and ignore those that only affect performance, such as
  thread counts. Reject anything else with a clear error.
- **No LTO compilation.** Reject LTO inputs that need compiling. Link the
  object files the compiler produces from them.

This is the only roadmap for the Lean linker. To start a session, say
"work on stream N of `clanker-docs/lean-linker-roadmap.md`".

## Working on a stream

1. Read your stream, the documents it links and recent commits on `proofs`.
   Rerun the failing examples, since they may have been fixed. They were
   checked at `162398c65a` (2026-12-22).
2. Take the first unfinished item under **Next**. Reproduce the failure
   with a small input, fix the general cause and add a test which also
   compares GNU ld or LLD and Bald where they support the input.
3. Keep proofs current with the code. A new feature needs a statement of
   what the output means, not just a successful link.
4. Keep changes in focused modules and stay within your stream. If
   another stream's feature is missing, use a small fixture and carry on.
5. When an item lands, delete it here in the same commit and put lasting
   detail in the feature document. A stream is finished when its
   **Done when** programs pass locally, the work is pushed and a CI job
   will run their tests.

**Since 2026-12-29, push to `main`.** Nothing has gone to `proofs` since 26 December, and nobody merges it now. Until
stream 107 runs again, read `main` for `proofs` in the rules below, and stream 133 for stream 107.

**While stream 107 runs, push to `proofs`, not to `main`.** Most changes on `main` come from work outside this roadmap. The branch `proofs`
collects the commits of all streams, and stream 107 [merges the two](#stream-107-merging-and-ci) many times a day.
Push small, tested commits there, unless your session was told to use a branch of its own, and start new work from it.

- Never force-push `proofs` or `main`, and don't merge `main` into `proofs` yourself. If you need something from `main`
  now, ask stream 107.
- Rebase only your own unpushed commits, onto `proofs`. Tell stream 107 of any test that already fails there without them.
- Push to `main` only to fix a fault that gives users a wrong or broken output now. Tell stream 107, which brings the fix
  into `proofs`.
- Where this file tells a stream to push its work to `main`, read `proofs`. An item has landed once it is on `proofs`.

Streams 12 and up [have more rules](#rules-for-these-streams).

**When you change Rust that every link runs.** Bald must not get slower for a proof. Count instructions on a real C++ link
as well as on synthetic ones, and compare per function, since other streams' changes can hide a loss:
`scripts/count-by-function.py OLD NEW --only bald_your_crate -- --flavor ld.bfd ...`.

**When `proofs` moves before you can push.** Don't start all the checks again each time. Once they
have all passed on a recent `proofs`, fetch and see what changed since:

- If nothing that your checks read changed (your crates and their dependencies, the Lean modules
  and scripts that you use), rebase, run `scripts/check-before-commit.sh --quick` and push at once.
- If something did, rerun the checks that read it, then look again.
- For proofs, `scripts/changed-proofs.py REV` tells you which these are. REV is the commit of your
  last proof run, so that it covers both your commits and what `proofs` brought. Prove its first
  list again and compare the translations of the second, both with the commands that it prints.
- If that list is long because of other streams' commits, commit your work, rebase and use
  `scripts/changed-proofs.py origin/proofs` instead. It lists only what your own commits can break. Every other
  proof reads what it reads on `proofs`, so your push can't break it. Do both lists on the rebased tree. If `proofs` moves
  again before you push, run the script with the commit of that proof run, and rerun only those of your list that
  it names again. If a proof fails without your commits too, tell stream 107 and push.
- If `proofs` keeps moving under slow suites, don't run them in circles. Once your whole list has passed on a recent
  base, push after a rebase if all of this holds, although the script names suites again:
  - Since that base, `proofs` has edited nothing that you changed, and no code or proof that your change relies on.
    New version numbers don't count.
  - `scripts/check-before-commit.sh --quick` passes on the rebased tree, and so do the tests of the crates that you changed.
  - If `check-aeneas.sh --control` is on your list, the control programs of the rebased tree match `control.sha256`.
    `check-before-commit.sh` names the changed functions that these programs copy, also those that a merge brings,
    with the commands to run. It only reads names, so other changes can alter a program too.

  Right after the push, run the suites that the script named once more, now with their mutants, on `proofs` with your commits. If one fails, fix it at once,
  or revert your commits if that takes more than about an hour. Tell stream 107 either way.

**Each theorem with hypotheses needs an example.** Otherwise the hypotheses may contradict each other, or ask for what no real link has, and the theorem says nothing.
An example is a theorem without hypotheses whose proof hands all of them to it. `check-crates-aeneas.py` fails for a new theorem without one ([how it decides](aeneas.md#theorems-without-an-example)).

- The example has at least one of each thing that the theorem speaks of, such as a member that is loaded, a new name, a relocation or a second file. An empty link won't do.
  One taken from a real link of the corpus is best.
- [without-example.tsv](../verification/aeneas/without-example.tsv) lists the older theorems without one, by stream. Do yours before you prove new theorems.
- If there can be no example, withdraw the claim in the documents at once, and tell stream 133 and the roadmap session.

**Mutants run after the push.** The check that a proof fails for deliberately broken code doesn't hold up a push.
Add `--clean-only` to the commands that `changed-proofs.py` prints to leave the mutants out:

- Before the push, every proof on your list passes in both overflow modes without its mutants, and all other checks above pass.
- The mutants compile. The full `scripts/check-before-commit.sh` compiles those that are new or whose Rust file changed since you left
  `origin/main`, and proves nothing about them. `--quick` and `--lean-only` skip that, so run `scripts/check-mutants.py` again after a rebase that
  touched a mutation table or a file that your mutants edit.
- Start the mutants of your list right after the push, on `proofs` with your commits, before you begin other work. A mutant
  that was already rejected with the same code and proofs needs no second run.
- A mutant that isn't rejected means that a proof is too weak. Fix that at once, or revert your commits if it takes more
  than about an hour. Tell stream 107 either way.
- Report an item as landed after the push, but say that its mutants are still running until they have all been rejected.

Push finished work to your session's own branch before you start, so that it is not lost
with the container. After three failed tries, leave it there and tell stream 107,
which merges it.

**Don't wait for CI.** A full run takes an hour or two. Run the tests and proofs that your
change affects locally, push, and take the next item. Where a stream says that
something passes in CI, a passing local run and a CI job that includes it are enough.
Only stream 107 starts or follows the proof workflows (`aeneas.yml` and `lean-proofs.yml`).
If something can't run locally, such as a Mach-O program on a Mac, start only the workflow
for it and carry on while it runs. If a run is all that is left, say in your final
report what is unconfirmed, and finish.

## Paused since 2026-12-30

All streams of this roadmap are paused, and what was finished is on `main`. Each stream's section says what is proved, what it assumes, what is left and
which branch holds unfinished work. To go on, take the focus on ELF [below](#elf-first), in this order:

1. **The Aeneas fork.** More finished and half-finished proofs wait for it than for anything else. Commit 46696040 has the fixes so far, but the pin on `main` is older. Compare all catalogs
   with it, repair the proofs whose Lean changes, and move the pin. Then take the ELF rows of [what it can't translate](aeneas-gaps.md).
2. **Take back the rewrites of Bald that were made for a proof**, wherever the fork then takes the original, and move the proofs over. They are: `merge` and `layout` for Mach-O
   ([156](#stream-156-mach-o-addresses)), the guard in `named` of bald-pe-resolve-target ([146](#stream-146-pe-contents)), the loop of `archive_resolve` and the replay in `load_order.rs`
   ([131](#stream-131-the-claim-for-webassembly)), and the COFF object parser, which stream 145 cut into smaller functions. Nobody has tried the original parser with the new fork.
   Don't rewrite Bald for a proof again, even if it costs nothing.
3. **Mistakes that are known and not fixed.** The claim refuses right files in these cases: constants in an executable LOAD, with `--no-rosegment` or `-z noseparate-code`
   (`claude/stream-156-shared-code` has the fix without all proofs), [16-bit distances from 32768](claim-stages.md#contents), and
   [an export that GNU ld leaves out in one order of three files](link-claim.md#where-gnu-ld-and-lld-differ). The Lean linker refuses links that use
   [a name from a dropped COMDAT copy](claim-stages.md#winners-common-and-comdat-groups) in two cases, and in LLD mode the claim does in one.
   [The short description](short-dynamic.md) is behind the claim. Bald leaves out [one library in a group](#which-libraries-stay-with---as-needed) that GNU ld keeps.
   With `--kill-at`, Bald keeps [the first export's number and flags](pe-link-claim.md#exports-that-are-asked-for-twice), where GNU ld joins them.
4. **The stages that are still assumed**, by [the statements of the stages](claim-stages.md) and [the inventory](lean-proof-status.md).

## ELF first

**Since 2026-12-30 the focus is on proving ELF links.** The PE, WebAssembly and Mach-O streams (131 and 134 to 156) stop at a good point, and their
sessions move to ELF. Nothing that was begun is dropped:

1. Finish the item in hand and land it on `main`. Don't begin another one for your format.
2. Land what is finished but unpushed. Take back rewrites of Bald that were made for a proof, with the proof moved over to the original code.
   What waits for a fix in the Aeneas fork stays on your branch, with its name and what it waits for in your stream's section. When the fix
   is on `main`, land that work first, then go on with ELF.
3. Leave nothing half done: no line of yours in [without-example.tsv](../verification/aeneas/without-example.tsv), all mutants rejected, no test that fails because of you.
4. Bring your stream's section and the document of its claim up to date: what is proved, under which assumptions, what is left and what comes next. Someone who
   has never seen the work must be able to go on from there.
5. Then start on the ELF part below.

| ELF part | Session of stream | Start with |
| --- | --- | --- |
| Reading objects (79) | 139 | State the finished proofs for [the one claim](link-claim.md), and [what is still assumed of objects](claim-stages.md#objects-as-inputs) |
| Archives and loading (80, 122) | 145, 144 | The archive search with libraries in between. 145 has the reader and indexes, 144 the order of loading |
| Names (81, 122) | 148, 131 | 148: winners, COMMON and COMDAT groups for every kind of output. 131: visibility, versions and version scripts |
| Shared libraries as inputs (121), `--as-needed` and exports (122) | 150, 141 | 150: [what is still assumed](claim-stages.md#shared-libraries-as-inputs). 141: which libraries stay, and what is exported |
| Live sections (82) | 155 | `GcDriven`, what the driver does between the proved functions. Paused, see [what is next](#elf-live-sections-82) |
| Order and addresses (83, 85, 125) | 147, 156 | 147: order and the room for linker-made tables. 156: segments, RELRO, the thread-local block, values of symbols |
| Merged sections (84) | 138 | From the input files to `Merged` |
| Slots (123) | 152 | Tables of the whole link that serve each relocation |
| Dynamic tables (124), headers and section table (89) | 143, 136 | 143: symbols, versions and hash tables. 136: the dynamic section, headers and `File.open` |
| Contents (87, 126) | 135, 146, 151 | 135: fields of input sections, with changed instructions. 146: words of the GOT and PLT. 151: relocations for the loader, RELR and IRELATIVE |
| Unwinding and startup (88, 127) | 153, 149 | 153: `.eh_frame` and its search table. 149: resolvers and startup code of static programs, and the PLT's records |
| Arguments (90, 128) | 140, paused | From the state of the parser to `LinkArgs`, then `PatternClaim` |
| LLD mode ([132](#stream-132-the-claim-in-lld-mode)) | 132 | As it is |
| Proofs that keep passing ([133](#stream-133-proofs-that-keep-passing)) | 133 | Failures on `main`, and the modules that no job compiles |
| [The short description of dynamic output](#stream-158-the-short-description-of-dynamic-output) (158) | 158 | About the Lean linker and the claim, not about Bald |
| [The Aeneas fork](#shared-parts) (157) | 157, 142 | First what finished proofs of any format wait for, then what ELF parts report. Stopped on 2026-12-30: [what is left](aeneas-gaps.md) |

- [The checked inventory](lean-proof-status.md) and [the statements of the stages](claim-stages.md) say what each part owes. Read both before you prove anything, and look for proofs that exist already.
- Prove each part for every kind of x86-64 output in GNU mode, and name what LLD mode changes. The parts join in `driver_system`.
- The `Driver*` modules belong to other people, who are proving one small static link from end to end. Read and use them. Agree with their authors before you edit them.
- Incremental links (91 to 95) and other architectures come after this.

## Where the work stopped

For current ELF proof integration, start with the [checked proof inventory](lean-proof-status.md). It records the audited revision, production gaps and refresh command. The priorities below are historical. Invocation selection and lazy duplicate refusal for the reference have since landed.

Everything that was begun has landed or is replaced. Only `claude/stream-119-search` still holds something for later ([stream 115](#stream-115-differences-in-balds-dynamic-names)). Each stream's section says what it lacks. In this order it brings the most:

1. **LLD mode in the claim** ([stream 132](#stream-132-the-claim-in-lld-mode)). [The claim](link-claim.md) is about GNU mode, but Bald follows LLD unless it's called `ld.bfd` or gets `--flavor ld.bfd`.
2. **Finished proofs under the one claim.** The proofs of streams 79 to 90 about Bald end in [the intermediate form](claim-stages.md#freestanding-links) for freestanding links.
   Stage by stage, state them for `Means`. Reading objects (79) should be the easiest.
3. **Reader agreement.** The [stream 121](#stream-121-shared-libraries-as-inputs) witnesses now distinguish equal-sized records by tag. Connect the remaining foreign reader contracts to production.
4. **Examples** for the theorems that have none, so that nobody proves something vacuous.

Check these first:

- Stream 130 was stopped before its last count of what a reader must review.

**Unwind section names.** With a second function's assembler-generated CFI renamed to `.eh_frame.extra`,
LLD 22.1.8 relocates the section as ordinary data and indexes only the first function in `.eh_frame_hdr`.
GNU ld 2.44 merges both into `.eh_frame` and indexes both. Bald used to index both in either mode.
[The driver tests](../crates/bald/tests/elf/eh_frame.rs) also check that in default and explicit LLD mode
a retained writable `.eh_frame.payload` keeps its relocation target through GC, while an unused sibling disappears.

**Incremental ELF patch costs.** The original 18% and 12% measurements lack commands.
[Reconstructed cases](../scripts/bench-elf-patch-definitions.py) trace the increase to
30520dec74, which checked lost definitions on eager objects to keep constructors in order.
For 2,000 same-size edits the first and second patches used 22.57% and 19.93% more instructions.
For 500 growing functions they used 4.95% and 4.25% more. The change at ef71eaedf8
moved both cases by less than 0.1%. The set difference in c20d168998 preserves the order check
and saves 17.49% and 29.24% in the first case and 4.27% and 6.66% in the second against
f42d93d6e3. These are median Callgrind instruction counts from three runs.

## Streams at a glance

Numbers give the priority. The unfinished streams from 1 to 6 can run at the same time.

| Stream | Goal | Best started |
| --- | --- | --- |
| **Finish the linker** | | |
| [1](#stream-1-one-linker) | One command and one pipeline that compiler drivers can call | Finished |
| [2](#stream-2-static-elf) | Static glibc programs | Finished |
| [3](#stream-3-x86-64-pic) | Every x86-64 relocation, static PIE with libc | Finished |
| [4](#stream-4-dynamic-linking) | Dynamic programs against real shared libraries | Finished |
| [5](#stream-5-tls-and-language-runtimes) | Ordinary C++ and Rust programs | Finished |
| [6](#stream-6-output-options) | Debug info, symbol tables, `-r` and common options | Finished |
| [7](#stream-7-linker-scripts) | Scripts in every output mode | Finished |
| [8](#stream-8-other-64-bit-architectures) | TLS, PIE and dynamic output beyond x86-64 | Finished |
| [9](#stream-9-32-bit-and-big-endian-targets) | Bald's remaining ELF targets | Finished |
| **Prove equivalence** | | |
| [10](#stream-10-rust-equivalence) | Fresh Bald links match the reference | The driver now, the rest after 79 to 90 |
| [11](#stream-11-incremental-equivalence) | Incremental Bald links match the reference | After 10, joining 91 to 95 |
| [75 to 95](#streams-75-to-95-prove-an-elf-link) | The parts of 10 and 11 | See [the order](#streams-75-to-95-prove-an-elf-link) |
| **Other formats** | | |
| [12](#stream-12-shared-core) | Code that every format imports | Finished |
| [13](#stream-13-integration) | Merge the format streams and keep CI passing | Finished |
| [14 to 19](#pecoff-streams-14-to-19) | Parts of the PE/COFF linker | Finished |
| [20 to 25](#webassembly-streams-20-to-25) | Parts of the WebAssembly linker | Finished |
| [26 to 31](#mach-o-streams-26-to-31) | Parts of the Mach-O linker | Finished |
| [32 to 34](#streams-32-to-34-basic-linkers) | A basic linker for each format | Finished |
| [35 to 47](#streams-35-to-47-features) | Features of each format | Finished |
| **Bald's own code** | | |
| [48 to 56](#streams-48-to-56-prove-balds-rust) | Prove Bald's PE, Wasm and Mach-O code against the reference | Finished |
| [57 to 65](#streams-57-to-65-hunt-for-bugs-in-bald) | Find Bald bugs with the finished checkers | Finished |
| [66 to 74](#streams-66-to-74-replace-the-rust-validators) | Replace the Rust validators with Lean checkers | Finished |
| **Shared work** | | |
| [96 to 106](#streams-96-to-106-lean-proofs-of-production-rust) | Retire bounded harnesses | Finished |
| [107](#stream-107-merging-and-ci) | Merge the proof streams and keep CI passing | Paused |
| [108](#stream-108-the-older-dynamic-linker) | Remove the profiles of the older dynamic linker, keeping its proofs | Finished |
| [110](#stream-110-thread-local-proofs) | Port its proofs about thread-local accesses | Finished |
| [111](#stream-111-unwinding-proofs) | Port its proofs about unwinding, exceptions and class descriptors | Finished |
| [112](#stream-112-input-selection-proofs) | Port its proofs about input selection and collection | Finished |
| [113](#stream-113-faults-that-other-streams-found) | Fix faults that streams 9, 73 and 108 found | Finished |
| [114](#stream-114-dynamic-links-like-gnu-ld-and-lld) | Make the Lean linker agree with GNU ld and LLD on dynamic links | Finished |
| [115](#stream-115-differences-in-balds-dynamic-names) | Fix Bald's dynamic symbols where streams 74 and 114 found differences | Finished |
| [116](#stream-116-a-faster-lean-checker) | Check the largest links in Lean, and those with `--icf` in full | Finished |
| [117](#stream-117-common-options-that-the-reference-refuses) | Add the common options that the reference refused | Finished |
| [118](#stream-118-the-claim-for-every-elf-output) | State the equivalence claim for programs with a C library, PIEs, dynamic programs and shared libraries | Finished. [120](#proposed-streams) and [129](#proposed-streams) follow it now |
| [119](#stream-119-a-short-description-of-a-correct-program) | A short description of a correct program, which the detailed one implies | Paused |
| [120](#stream-120-stages-for-all-kinds) | One statement for each stage of the links that stream 118 added, tested on what Bald returns | Paused |
| [124](#stream-124-dynamic-tables) | The dynamic tables that Bald writes say what the claim about whole links asks for | Paused |
| [125](#stream-125-layout-for-all-kinds) | Bald lays out every kind of x86-64 output as the claim asks | Paused |
| [129](#stream-129-the-limits-of-the-reference) | Remove the limits of the reference, so that the claim covers more links | Paused |
| [130](#stream-130-proofs-that-survive-edits) | Replace the proofs that nearly any edit of the Rust breaks | Paused |
| [121](#stream-121-shared-libraries-as-inputs) | Prove that Bald reads shared libraries as the claim says | Paused |
| [122](#stream-122-selection) | Prove that Bald chooses the files, definitions, exports and sections that the claim asks for | Paused |
| [123](#stream-123-slots) | Prove that Bald gives each relocation the slot that it needs | Paused: `link_enough` is proved, Bald's own tables are [not connected to it yet](#stream-123-slots) |
| [127](#stream-127-unwinding-and-startup) | Prove that every kind of output has the unwind records that the claim asks for, and that startup finds its resolvers | Paused. The claim holds for Bald's writer, [given what other stages owe](#stream-127-unwinding-and-startup) |
| [131](#stream-131-the-claim-for-webassembly) | Prove that a WebAssembly link by Bald is correct. [The claim](wasm-link-claim.md) and its stages are stated, and the order in which Bald reads files is proved. Its [ELF part](#stream-122-selection) is the visibility of names, which is proved for names with a definition and without a version. Versions and version scripts come next | Paused |
| [132](#stream-132-the-claim-in-lld-mode) | Extend the ELF claim to LLD mode, which Bald uses by default | Paused |
| [133](#stream-133-proofs-that-keep-passing) | Keep every proof passing on `main`, repair those that no longer match Bald and make them last | Paused |
| [134](#stream-134-valid-webassembly-modules) | Prove that valid files give a valid WebAssembly module | Finished |
| [135](#stream-135-webassembly-code-and-data) | Prove that Bald fills in the code and data of a WebAssembly module as the claim asks, and [the fields of ELF sections](#stream-135-fields-of-elf-sections) | Paused |
| [136](#stream-136-webassembly-sections) | Prove that Bald writes the imports, exports, tables and limits that the claim asks for | Paused |
| [137](#stream-137-webassembly-liveness) | Prove that Bald keeps everything that a WebAssembly module needs | Paused |
| [138](#stream-138-webassembly-numbers) | Prove that Bald numbers functions, globals and types and places memory as the claim asks | Paused for ELF |
| [139](#stream-139-reading-webassembly-links) | Prove that Bald reads the command line, archives and objects of a WebAssembly link as the Lean linker does. Each section of an object and its relocations are proved | Paused for [ELF](#elf-first). The whole object and the scan of archive members wait for 157 |
| [140](#stream-140-webassembly-startup-and-custom-sections) | Prove the startup code and custom sections of a WebAssembly module | Stopped for [ELF](#elf-first). Custom sections wait for 157 |
| [141](#stream-141-the-claim-for-mach-o) | Prove that a Mach-O link by Bald is correct. [The claim](macho-link-claim.md) and its stages are stated. The stage about optimization hints is proved, and selection from the files to the names. For ELF: [which libraries stay](#which-libraries-stay-with---as-needed) | Paused |
| [142](#stream-142-the-claim-for-pecoff) | Prove that a PE/COFF link by Bald is correct. [The claim](pe-link-claim.md) and its stages are stated, and the headers stage is proved | Paused. Base relocations wait for 157. A fix for the fork is ready to be merged |
| [143](#stream-143-pe-imports-and-exports) | Prove that Bald writes the imports and exports that a PE link asks for | Paused |
| [144](#stream-144-pe-selection) | Prove that Bald loads the library members that GNU ld loads, with libraries in between, for [ELF](#elf-first). [Where it stands](#stream-10-rust-equivalence) ("Assumptions about the archive drain"). Before that, the members and definitions that the PE claim asks for | [Paused](#where-stream-144-stopped) on 30 December 2026. Parts wait for 157 |
| [145](#stream-145-reading-pe-links) | Prove that Bald reads the command line, libraries and objects of a PE link as the Lean linker does. Objects, options in objects and the header options of `lld-link` are proved | Stopped for [ELF](#elf-first): the archive reader and its indexes. Parts wait for 157 |
| [146](#stream-146-pe-contents) | Prove that Bald fills in the contents of a PE file as the claim asks. For ELF, [the GOT and the PLT](#stream-146-the-got-and-the-plt) | Stopped on 2026-12-30. Two parts for PE and four faults for ELF wait for 157 |
| [147](#stream-147-pe-places) | Prove that Bald places the sections of a PE file as the claim asks | Stopped for [ELF](#elf-first) |
| [148](#stream-148-pe-liveness) | Prove that Bald keeps everything that a PE file needs | Paused. For ELF: [winners of names, COMMON and COMDAT groups](#elf-winners-common-and-comdat-groups) |
| [149](#stream-149-pe-tables-exceptions-and-resources) | Prove that a PE file by Bald has the right exception rows, thread-local data, load configuration and resources | Paused. The finished proof for PE on `claude/stream-149-families` waits for 157 |
| [150](#stream-150-reading-mach-o-links) | Prove that Bald reads the command line, archives, objects and stubs of a Mach-O link as the Lean linker does. Archives, objects and dylibs are done | Paused. Finished proofs about rewritten readers of options and stubs are on `claude/stream-150-record` |
| [151](#stream-151-mach-o-fields) | Prove that Bald fills in the relocated fields, stubs and bytes of a Mach-O image as the claim asks. The words of optimization hints and the loop over a section's relocations are done | Paused, also the ELF part. Three finished commits on a branch wait for 157 |
| [152](#stream-152-mach-o-pointers-exports-and-startup) | Prove that a Mach-O image by Bald has the pointers, exports and initializers that the claim asks for | Stopped for [ELF](#elf-first) |
| [153](#stream-153-mach-o-unwinding) | Prove that the unwinder finds the right record of each function in a Mach-O image by Bald | Stopped for [ELF](#elf-first) |
| [154](#stream-154-mach-o-header-and-libraries) | Prove that Bald writes the header, libraries and load commands that a Mach-O link asks for | Finished |
| [155](#stream-155-mach-o-liveness) | Prove that Bald keeps everything that a Mach-O image needs | Stopped for [ELF](#elf-first) |
| [156](#stream-156-mach-o-addresses) | Prove that Bald gives the pieces and sections of a Mach-O image the addresses that the claim allows | Paused. The original code of `merge` and `layout` goes back once [Aeneas takes it](#stream-156-mach-o-addresses) |

Streams 10 and 11 join
the proofs of 75 to 95, so they finish last. Keep the existing proofs passing.

## Stream 1: One linker

Give the reference one command and one pipeline. Own shared structure and
the options compiler drivers pass. Leave linking features to the other streams.

**Finished.** [One command](link-reference.md#the-command) covers every output
kind and takes the options that drivers pass. It has one parser, one [job type](link-reference.md#from-inputs-to-output)
and no profiles. [One set of stages](system-link.md) links dynamic output,
static PIEs and static programs with a C library.

Freestanding static executables, placement scripts and other architectures still have separate
stages, because [stream 10](#stream-10-rust-equivalence)'s theorems are about them. `LinkReferenceMain` is their
older front end. Tests still link with it if they are about those stages: `link_reference.py`,
`link_reference_layout.py`, `link_reference_unwind.py`, `link_static_libc.py`, `link_arch.py` and `link_pic*.py`. The others
only use its audits. The stages and that front end can go once stream 10 is proved.

## Stream 2: Static ELF

Link static x86-64 executables against the system's `libc.a`.

**Finished.** [The static linker](link-reference.md#static-c-library-programs)
takes the files, libraries and search paths that `gcc -static` or
`g++ -static` passes. CI runs programs using `printf`, `malloc`, `qsort`,
`libm`, threads and C++ exceptions linked that way. The
[linker command](link-reference.md#the-command) takes the whole driver command.

## Stream 3: x86-64 PIC

Own [x86-64 GOT addressing](link-pic.md), relaxation and TLS code sequences.

**Finished.** Every x86-64 relocation Bald accepts is supported or
[listed with a reason](link-pic.md#relocation-codes), and every TLS access model
relaxes to local-exec. [System links](system-link.md#static-pie) take the
`gcc -static-pie` command, and CI runs C and C++ programs linked that way.
`--audit` accepts [static PIEs with TLS and unwind tables](link-pic.md#audit-external-tls-and-unwind-tables)
from GNU ld, LLD and Bald.

## Stream 4: Dynamic linking

Link dynamic programs against the shared libraries installed on the system.
Own [dynamic metadata](link-dynamic.md), runtime binding and library reading.

**Finished.** [System links](system-link.md) take the exact link command
from `gcc` or `clang` and use the installed libraries and startup files.
CI runs a multi-file C program using stdio, `qsort`, `libm` and pthreads as
PIE and non-PIE. Work that remains on the old dynamic command is in stream 108.

## Stream 5: TLS and language runtimes

Link ordinary C++ and Rust programs, including [unwinding](link-unwind.md)
and [dynamic TLS](link-tls.md).

**Finished.** [System links](system-link.md#language-runtimes) run through the
`g++`, `clang++` and `rustc` commands themselves in CI, with static and shared
language runtimes. The programs use iostreams, containers, exceptions,
`HashMap`, threads and panics. Unwind records are read by their format in system links
and in [static programs](link-reference.md#unwind-record-streams), for every code
model.

## Stream 6: Output options

Produce the non-loaded output and options that real builds rely on.
Own the [output options](link-output.md), the [option list](link-options.md) and the
stage that writes everything behind the loaded image.

**Finished.** GDB debugs C and C++ programs of every output kind. Symbol
tables, `-r`, `--emit-relocs`, `--icf` and the other options in those documents
work. CI fails if Bald gains an ELF option that the list does not cover.

## Stream 7: Linker scripts

Apply one [script engine](link-reference.md#script-placement) to every kind of output.

**Finished.** [`-T` works](system-link.md#placement-scripts) for programs, static
and dynamic PIEs and shared objects on x86-64. CI links with GNU ld's default
scripts and with the UEFI script of gnu-efi. A Linux kernel links with
its own script and boots. ROM images for x86-64, AArch64 and RV64 can use
`OVERLAY`. Output with a loader rejects it, since the members share addresses.

## Stream 8: Other 64-bit architectures

Bring [AArch64, RV64, LoongArch64 and PowerPC64 ELFv2](system-link.md#other-machines) up to
x86-64.

**Finished.** [System links](system-link.md) take the commands of the
cross compilers for static, static PIE, PIE, non-PIE and shared output. CI
links the C, C++ and Rust programs of streams 4 and 5 for all four and runs
them under QEMU. Programs without a C library
still use the older static stages for these machines.

## Stream 9: 32-bit and big-endian targets

Cover the other ELF targets Bald supports: i386, x32, ARM, PowerPC,
s390x, m68k, SPARC V9 and SH-4.

**Finished.** [System links](system-link.md#other-machines) take the commands of the cross
compilers for all eight, in every output mode that their C libraries support. CI's `machines` job links
C, C++ and Rust programs and runs them under QEMU, apart from x32. Those ran once on
a Debian kernel. [LinkReferenceCompare](system-link.md#static-files-of-other-machines) checks static files of
other linkers for these machines, and `bald-validate-elf32` is gone.
[The limits](system-link.md#limits) list what is left out.

## Stream 10: Rust equivalence

Prove that a fresh Bald link has the same observable result as the
reference, using [translated Rust](link-reference.md#from-translated-rust-to-loaded-bytes).

**Now:** for static, non-PIE x86-64, the translated writers produce the
reference's bytes for every initialized section. The proof covers binding,
symbol values and sizes under stated assumptions. Lean still supplies
the traversal, some input decoding and the glue between crates.
Bald's stages [together imply](link-reference.md#the-stages-of-bald) `Equivalent`, if each meets its claim.
[Bald's driver](aeneas.md#the-elf-driver) gives what these stages give in their order, on every route of a fresh link.

It now waits for streams 79 to 86, 88 and 90, which prove the claims. Streams 82 and 87 to 89 also have to prove one fact
each about the driver, `Faithful.overlap` and `Faithful.apart`, which the list of assumptions below explains.

**Next**
- Fill in `Stages` with the translated functions as [streams 79 to 90](#streams-75-to-95-prove-an-elf-link)
  land, and prove `Correct` from their theorems. The join then gives
  [Equivalent](link-reference.md#equivalence-with-bald), which runs from
  the arguments and input files to the output file.
- Give the functions of `Calls` in [LinkRoutes](../verification/LinkRoutes.lean) their translated bodies as well.
  `driven` in [BaldDriver](../verification/aeneas/BaldDriver.lean) makes `Stages` out of them.
- Add each remaining assumption to the list below, with the reason for it.
- Extend the theorem to static programs with a C library, PIEs and dynamic output. So far it only covers freestanding
  static programs. [The claim for all kinds](link-claim.md) is stated and tested, and [stream 118](#stream-118-the-claim-for-every-elf-output)
  proposes the streams that prove it.
- After that, share symbol resolution, GC and section placement between static
  executables and the system link stages. Streams 75 to 90 are about the separate stages, so not before.

**Assumptions about parallel code.** The [model of `bald-par`](aeneas.md#parallel-code)
cannot prove these about Rust:

- Rayon runs a parallel iterator, reduction, sort or join in one of the ways that a `Par`
  describes: it cuts the items into neighbouring runs, calls the closure for each item, puts the
  results in order, and returns when every call has. Rayon has no proof of this.
- Rayon's sorts meet their documentation: a sorted permutation, which keeps equal items in order
  if the sort is stable. Nothing is assumed for an order that is not a strict weak one.
- `scope` runs each spawned job exactly once and returns after the last one. Aeneas rejects the
  signatures of `scope` and `Scope::spawn`, so this is about the scope itself and not a model of it.
- Atomic operations on one word happen in one order. `fetch_or` returns the word just before its own
  write, and a load returns some earlier value. Rust promises this for `Relaxed` too.
- A closure writes only what it returns, what it was given by `&mut`, and atomics. The borrow
  checker ensures this for safe Rust. The translation does not show a write through an atomic,
  lock, `Once` cell or raw pointer, so a proof about such a closure must say what it does there.
- `install_in` and the size of a pool change who does the work, never the result. A closure that
  asks for the number of threads or its own index is outside the model.
- The index over the fragments of a merged section (`FragMap::map_offset`, `bald-merge-radix`) finds
  the fragment that holds an offset, and the getters of `FragMap` describe one table. The table is
  filled in lazily through `Once` cells, which Aeneas cannot translate. `SymbolValues.Table` states this.
- rustc and LLVM keep the meaning of the Rust that Aeneas translated, on every thread.

**Assumptions about command lines.** The [theorems](aeneas.md#command-lines-of-an-ordinary-elf-link)
start at `words::start`. Stream 90 should remove all of these except the last:

- `parse_options` calls `words::start` with the whole line and with `ParseState::default()`, and says that the driver follows GNU
  ld (`First`). All words are UTF-8, and neither `BALD_INCREMENTAL` nor `--chroot` is set. After a line that this read
  to its end, it returns the state at once, unless an option set `output_format`. Only `settle_front` runs in between. It passes on what the
  options ask of the diagnostics and of the list of exports, and changes nothing that the theorems use.
- `bald-response` gives `posix_words` the text of a response file up to its first zero byte, and keeps the words that it returns.
  [ResponseReference](../verification/aeneas/ResponseReference.lean) shows that `CoreLink.Command.splitGnu` reads the same words.
  `bald-response` also expands files inside it. Nothing in the environment adds options.
- `bald-args` changes nothing between `parse_options` and `build_elf_args` and copies `mode.shared()`. The driver starts at `_start`.
- `bald-input` passes `bald_input_selection::find` the directories that `bald_input_selection::directory` gives for 0, 1 and so on. It gives that function the
  numbers of the directories of the command, of all listed ones with those of scripts, and of `x86_64_dirs`. The directory of `--sysroot` replaces the bytes that
  `bald_input_selection::sysroot_marker` counts, also in a library script, and is in front of `x86_64_dirs`. It puts it in front of an absolute name in a script below it as well, and opens what it returns. Its lookup opens the path,
  gives `bald_library_target::takes` what it found there, with the first 20 bytes, and follows its verdict
  ([Lookup](../verification/aeneas/CommandLookup.lean)). The file with a member of a thin archive is next to the archive, unless its name is absolute. A name that is not UTF-8 names no file. It passes a library script to `bald_library_script::gather`, whose receiver is [proved](../verification/aeneas/ScriptReader.lean) up to two steps of its caller, which `CommandFiles.Scripts` describes. It reads for an `INCLUDE` the file that `bald_input_selection::find_from_here` finds in the search directories so far, and adds each `SEARCH_DIR` to the end of the list, unless the command has `-nostdlib`. A library script has at most 1 MiB, because Bald numbers groups with 32 bits and refuses more of them. Then it opens the names in order, and asks `find_script_input` for a relative one. Directories that a script adds count for all later names and inputs. A name in quotes is a file, even if it starts with `-l`.
- Each input gets its rank from `bald_input_rank::scan_ranks`, and each name in a script from `EntryRanks::next`. Later stages
  take the inputs of one rank as a group. [The proofs](aeneas.md#command-lines-of-an-ordinary-elf-link) show that these ranks
  make the groups of `CommandOpens.tree`.
- A path is its bytes, an `Arc` is its value, and a file exists if opening it finds one.

**Assumptions about the archive drain.** [DrainRun](../verification/aeneas/DrainRun.lean) proves the drain's choices
if no name is contested, and [LinkResolveReplay](../verification/LinkResolveReplay.lean) the replay in scan order if one is. Stream 80 should remove all of these but the write in the second:

- `drain_with_threshold`, `serial_step`, `append_rows` and the claims of `Chosen` (`admits`, `claim_names`, `note_defined`) take the
  steps of `Drain`. [LoadedMembers](../verification/aeneas/LoadedMembers.lean) proves this where no COMMON symbol waits for a definition, except for
  `note_defined`, which reports through an atomic. It assumes that no name is contested at the end, that no input in a group defines a name after its first provider
  (`group_shadows` is empty at the start).
  That the member in a name's own entry is its first in the command is [proved](../verification/aeneas/DrainStep.lean) for every table that
  lists the archives (`leads_exact`).
- After a member is loaded, each name's byte in the table holds its strongest definition in the loaded files, and the
  member's flag is set (`At`). [TableWrites](../verification/aeneas/TableWrites.lean) proves this for the byte if each write
  stores what `Definition::promotion` returns. The write goes through an atomic, which the translation does not show.
- The table lists the members that define each name (`Built`). [TableBuilt](../verification/aeneas/TableBuilt.lean) proves this for a table
  that `build_table` puts together as `Made` says, which is written by hand: it fills one shard after another from the lazy members in order,
  puts their slots into one row and joins their lists. The parts have proofs about their Rust, in `bald-resolve-lazy-shard`: a definition
  ([NameShard](../verification/aeneas/NameShard.lean)), what a member adds from its rows or its routes
  ([NameMember](../verification/aeneas/NameMember.lean)), and the joined lists ([NameLists](../verification/aeneas/NameLists.lean)). Open are
  `Routes::new` and `add_default_version_aliases`. `LazyTable::entry` finds the entry of a name in such a table
  ([TableLookup](../verification/aeneas/TableLookup.lean)), if the hash of the name leads to its shard and its bit is in the filter (`Looks`).
  Nothing proves yet that `build_table` and `Routes` agree on that. `Made` also assumes that two names never have
  the same hash and length.
- The queue starts with the strong references and tentative definitions of the named files (`Seed`). `collect_object_seed` lists those references of
  one object to names in the archives, in the order of its symbols, on one thread and in chunks on several
  ([SeedCollect](../verification/aeneas/SeedCollect.lean)). It assumes that the object has no COMMON symbol, that its metadata has the hashes of its
  names, that 2^15 more symbols would still fit into a `usize` (without overflow checks the end of the last chunk could wrap otherwise), and no
  `--wrap`. Nothing is proved yet about shared libraries there, or about `queue_file_seeds`, which puts the lists of all files into the queue.
- `speculate` marks every member of a segment as loaded before it reads their references. So it never queues a reference to a member
  that comes later in the segment, which the serial drain queues and then skips.
  [SegmentServe](../verification/aeneas/SegmentServe.lean) proves that a segment still loads what the serial steps load, and
  [SpeculateRun](../verification/aeneas/SpeculateRun.lean) that `speculate` does this, for every schedule. That
  covers the two functions behind it: `drop_defined_earlier` drops the references that a member of the segment serves
  ([DropKept](../verification/aeneas/DropKept.lean)), and `append_runs` appends the rest in order
  ([AppendRuns](../verification/aeneas/AppendRuns.lean)). No member may define the
  default version of a name (`World.defs`), because `drop_defined_earlier` looks only at the name itself. None does in the 974
  archives of a Linux machine with GCC, Clang and Rust.
- Which code chooses the members depends on the link, and only the first of these has a proof about its Rust. `engine::select`
  calls them for a GNU ld command unless noted:
  - `drain_with_threshold`, which speculates, where the archives are small or have fewer members than the link has other files.
  - `settle_in_scan_order` at once, where archives supply most of the files, and as a second attempt where the first is contested.
  - For an LLD command, `bald_resolve_extract_onepass::decide`, else `bald_resolve_extract_unordered::drain`, else
    `lld_order::settle`. The first two compute load times instead of walking a queue, and return nothing when they can't
    decide. Bald's tests compare them with the ordered drain (`BALD_INTERNAL_VERIFY_ONEPASS`,
    `BALD_INTERNAL_VERIFY_UNORDERED`). No stage statement mentions them.
  - [All 66 links with a C library](link-resolve.md#which-code-chooses-the-archive-members) of the survey end in
    `settle_in_scan_order` in GNU mode, and in `onepass::decide` in LLD mode. `speculate` decided none.
- [scan_loads](../verification/aeneas/ScanStart.lean) proves that `settle_in_scan_order` loads the reference's members, in the same
  order, for links without COMMON symbols. Members of one archive can have the same name: a reference then goes to the next one behind the
  member that makes it ([moved_exact](../verification/aeneas/ScanTwins.lean)). It starts with the open references of the
  named files (`Seed`). The loop and its start are the translated Rust (`scan_run`), and each round is a step of `Replay`
  ([ScanReplay](../verification/aeneas/ScanReplay.lean)). The translation shows the table as the same value in every round, because its
  bytes are atomics, so `scan_loads` is about rounds between which the table changes (`Rounds`). It assumes that there is no linker
  script, and in `Calm` that `GroupPasses`
  skips no visit that the scan takes, that no named file has a deferred COMMON symbol, and that no open reference of a loaded member
  leads back to an archive that GNU ld has passed for good. It says nothing about the references that `take_late_references` puts aside,
  which are those whose provider the scan has passed for good ([split_exact, ordered_stays](../verification/aeneas/LateRefs.lean)).
  Without a script the archive walk (`MapWalk`) then [holds back nothing](../verification/aeneas/ScanScript.lean), and what `Chosen` notes
  for LLD and for messages [changes no choice](../verification/aeneas/PickNotes.lean).
- **Named files between and behind archives.** Since 30 December 2026 `scan_loads` and `tracked_loads` cover libraries and objects that come behind an archive
  with one of their names, also those of `--as-needed`. GNU ld knows such a name only once it has read the file, so what an archive
  member needs depends on when it is loaded. Bald decides most of it before the scan, and the theorems assume that it does so rightly (`Late`, `rows` in `Inputs`,
  `open_` in `Seed`):
  - The table of names (`told`) has a definition of a named file only if the file comes before all archives with the name (`Named`). It may lack one, as
    it does for `--as-needed`.
  - The entry of a member's reference is missing only if GNU ld reads a named file with the name before it comes from the member to the provider (`Hid`), and it is missing
    then, unless the table has the name. `DsoShadows::hides` decides this. [hides_exact](../verification/aeneas/ShadowHides.lean) proves what it answers from the number of the
    first such file and from the `--as-needed` libraries with the name, of which it takes the first that GNU ld comes to while the name is open. [hid_exact](../verification/aeneas/ScanHides.lean) proves that this is `Hid` for
    names without such a library. Both leave out the LTO plugin. The queue has the references of the named files by the same rule.
  - `group_shadows` has the first file with a name that a loaded member asks for, if archives stand in a group with it (`Shades`). That `group_shadow` then answers as the replay needs is proved for the translated
    Rust ([shadow_exact](../verification/aeneas/GroupShadow.lean), [ScanLate](../verification/aeneas/ScanLate.lean)). `grouped` and `note_group_shadow` write down exactly that
    ([shades_exact](../verification/aeneas/ShadeNotes.lean)), given the table of the first files. If the first one stands in no group, they write down nothing, also if a later one does.
    Until 30 December 2026 `Shades` asked for the later one then, so the theorems said nothing about such links.
  - An object notes a name for that table exactly if it defines it and the first member with the name comes before the object ([notes_exact](../verification/aeneas/SeedNames.lean), for
    objects without default versions). The first file of the command that notes a name is the one that `hides` needs ([first_files](../verification/aeneas/ScanHides.lean)).

  - An object is to put a definition into the table of names exactly if it defines the name and comes before the first member that has it, and as strong as its symbol is
    ([raises_exact](../verification/aeneas/SeedNames.lean), also without default versions). `apply` then raises the byte of the name, which the translation doesn't show.
    [SeedTable](../verification/aeneas/SeedTable.lean) says what that makes for a whole link: with those definitions the table is the one that the replay asks for (`named_exact`), and the strongest definition
    of a name that the objects put there is the strongest that belongs there (`told_strongest`, `object_raises`).

  Still to prove: that `dso_shadows` makes the table of first files from the notes (`SeedShadows` on the branch `claude/stream-144-shadows` proves it for a translation corrected by hand, and waits for 157), what a
  library notes and puts into the table, that a library that `hides` counts is one that GNU ld keeps, and that `resolve_filtered` applies it to each row of
  a member, which does not translate yet (157). The second example below has such a library, but Bald leaves nothing out there. That something is left out is only shown for the replay (`between_replay`).
- The Lean linker's own search (`Request.choose`) loads what `Links` loads, also in links with shared libraries: [Request.loads](../verification/SystemLoads.lean), with
  [what it leaves out](link-resolve.md). So `scan_loads` is about the linker of the claim, once Bald's record of each file is shown to say the same as the Lean linker's (`Says`).
- For one small link all assumptions of these theorems are proved together, so they do not exclude each other: a named file, and an
  archive of two members in its group. The example of [`scan_loads`](../verification/aeneas/ScanWitnessEnd.lean) runs the translated start
  of the loop and one round, and that of [`members_exact`](../verification/aeneas/DrainWitness.lean) one step of the drain. The second
  found that `members_exact` had said nothing: `Calm` asked for something of every state that a step can reach, and `Batch` could
  reach states that the Rust never makes. [DrainKeeps](../verification/aeneas/DrainKeeps.lean) now proves what a step keeps. The table
  of that link is also [made as `Made` says](../verification/aeneas/TableWitness.lean), from one shard written down by hand.
- For `scan_loads` there is a [second example](../verification/aeneas/PairLoads.lean), with what every static C program has: a name that two
  archives have, and a member that asks for a name. A library with both names lies behind the archives, in the same group. The translated loop makes two rounds. `members_exact` has no such example yet. A member of
  [DrainExample](../verification/aeneas/DrainExample.lean) asks for a name late.
- [tracked_loads](../verification/aeneas/GroupLinks.lean) says the same as `scan_loads` without `Calm.open_`, which had said that `GroupPasses::allows`
  skips the pass of a reference only if a loaded file defines the name. It follows from what `GroupPasses` notes: the named files up to the
  visit, and each loaded member (`Tracks`, [group_loads](../verification/aeneas/GroupLoads.lean)), and
  [GroupTells](../verification/aeneas/GroupTells.lean) proves that for the translated `allows` and `extracted`, also when they put
  the notes off until a group is read again. It assumes:
  - Bald uses this tracker (`Mode::All`), as all 30 links do that ask one, of the 280 in the survey. Without a tracker `Calm.open_` holds anyway
    (`inactive_skips` in [ScanDrop](../verification/aeneas/ScanDrop.lean)). `DensePasses` and `GrowingPasses`, for tables with several shards, have no proof.
  - Its list has the symbols of the named files in the order of the command (`Listed`). `eager::collect` makes such a list, on one thread and on several
    ([EagerTells](../verification/aeneas/EagerTells.lean)), if the global symbols of each named file say what its object in the reference needs and
    defines (`Speaks`, and `Exports` for a shared library). It assumes that `Definitions::keys` walks the names of a library, which
    [DsoListedKeys](../verification/aeneas/DsoListedKeys.lean) proves for another translation of it, that no input is a summary of an object, that
    no input waits for a later pass, and no hash keys, which Bald does not pass for this tracker.
    `par_flatten`, which joins the lists of several threads, is a definition in Lean and not the Rust.
  - The rows of a member spell its names (`Spelled`).
  - A shared library is a named file that defines its exports. The table has a second byte for each name, for what libraries define, and the larger of
    the two bytes counts (`Records`). Until 25 December 2026 `At` asked that this byte is zero, so these theorems said nothing about most links
    with a shared library. No library may define a name that a member hides (`Hides` in `Reads`) or that a waiting reference of a named file hides
    (`Stands`), because Bald then loads another definition. A library of `--as-needed` that Bald leaves out is not a file of the scan: Bald finds the
    libraries to keep first, and starts the scan again when that changes.
  - A name that the tracker has from the command line alone has a definition in a named file or in no member (`Settled`). Every executable has one: the
    entry point. Until 25 December 2026 `tracked_loads` allowed none, so it said nothing about any executable, which `scripts/scan-assumptions.py` showed.

  All its assumptions hold together for the second example ([tracked_pair](../verification/aeneas/TrackedPair.lean)), whose files are in one group.
  Its visits are all in a first pass, so it shows nothing about a group that is read again.
- **GNU survey on 30 December 2026.** `python3 scripts/scan-assumptions.py --all`, on Ubuntu 24.04 with GCC 13.3, Clang 18.1 and rustc 1.100, with
  Cargo's release profile. All 760 commands reached the GNU wrapper. The 214 freestanding links and the 480
  freestanding links with archives had no scan. All 66 with libc ran the scan with `Mode::All`. The last scan of each
  skipped no pass for a still unloaded target. No replay was skipped.

  The checks passed for **66 of 66**. 30 of these links loaded members: the static ones, and all of Rust. On 26 December it had been 57. The other nine were the dynamic executables of G++ and the links
  of Rust without a static libc. There `libgcc_s.so.1` or `libc.so.6` comes behind an archive with one of its names, or Bald finds out late that it stays. Its
  names are then not in the table, and references of members lack an entry. The theorems now allow for that.

  All 66 agreed on the members with the scan's final live flags and on both members and
  order with a Python replay of `LinkResolve.look` and `remainder .gnu` from the dumped names, archive boundaries and ranks. The shared outputs can set
  `skip_backward` because the scan checks the queued references themselves. The separate `members_exact` still restricts it.

  - GNU [seeding](../crates/bald-resolve-extract-seed-inputs/src/lib.rs) uses `Weak` (1) in the table for an unconditional library before the archive. `Exports.gives` requires that it
    provides the name, so the survey models exports as weak definitions for extraction.
  - What Bald decides for members that it doesn't load can be wrong, and is in the three dynamic links of G++: no member is loaded there, so it doesn't look which
    libraries stay. So the assumptions are only about loaded members (`used` in `Inputs`, `Late` and `Quiet`). `rounds_used` says that those at the end of the run will do.

  This is evidence about the last completed scan. It assumes the dumped rows and ranks, the identification of retained libraries
  by SONAME and DT_NEEDED, and ordinary unrenamed names without COMMON. It does not establish `Command.placed`, intermediate
  table states or atomic reads, the translation, or agreement with an independent GNU ld run. `tracked_loads` remains conditional.
- `scan_loads` needs no assumption that a name is uncontested: `Replay` says what `admits` and `after_provider` check, and
  [its proof](../verification/LinkResolveReplay.lean) shows that this is enough.
  The queue gives each reference its turn when the scan
  comes to its member ([ScanTurn](../verification/aeneas/ScanTurn.lean), with a model of `BinaryHeap`), if the table orders the
  archives as the command does (`Placed`). The steps `wait_for_next_visits` ([ScanWait](../verification/aeneas/ScanWait.lean)) and
  `has_turn` ([ScanDrop](../verification/aeneas/ScanDrop.lean)) have proofs too, and so has what a loaded member's
  definitions change ([ScanRecord](../verification/aeneas/ScanRecord.lean)): the names of the visit and of the archive, and the providers.
  [ServeScan](../verification/aeneas/ServeScan.lean) proves that `serial_step` does this and queues what the member needs.
  It does the same with the prepared lists of [definitions](../verification/aeneas/ScanListed.lean) and
  [references](../verification/aeneas/ScanAppend.lean), but no proof on `main` covers `MemberLists`, which makes them
  ([the branch `claude/stream-144-lists`](#where-stream-144-stopped) has the part about one member).
  [ScanFirst](../verification/aeneas/ScanFirst.lean) covers `wait_for_first_visits`. Not yet proved are COMMON symbols,
  and that `DensePasses` and `GrowingPasses` do what `tracked_loads` needs.
- The inputs lie in the order of the command, with their ranks and archive names (`Laid`), from which
  [ScanSeat](../verification/aeneas/ScanSeat.lean) gets the places (`Seated`, `Placed`). The queue has no
  reference that a passed archive alone could serve, which `Asks` excludes (`Passed`).

**Assumptions about the driver.** [The theorem](aeneas.md#the-elf-driver) covers the order of the calls and the values that
pass between them. It leaves these to other streams:

- If the driver marks live sections before it has bound every name, the names that it binds later change no
  mark (`Faithful.overlap`). The driver tests for this first, for example with `versions_bind_no_sections`. Stream 82.
- The threads that write the file write different bytes (`Faithful.apart`), and none reads what another writes. The `SAFETY`
  comments in `write_parallel` say so, but the compiler does not check it. Streams 87 to 89.

It also assumes these, which no stream proves yet:

- A function in `Calls` stands for the Rust call that the table names and the smaller ones around it: `select` includes the
  second selection for backward references (`bald_elf_gc_backrefs::replay`), `bind` the policies after `resolve_finish`, and `undefined`
  the collection of COMMON symbols just before it.
- A Rust function computes its function in `Calls` from the values that it gets. The ELF driver reads and changes some values in place,
  such as `Resolution`, so this includes that a draft of the layout leaves nothing behind that a later call reads.
- A result that the driver keeps is the one that the call would give again: objects parsed before selection has ended, sections
  scanned while archives load, and sections placed in an earlier round.
- Other calls that the table does not name change nothing for the links in question, for example `post_resolution::apply` without `--icf`.
- The new file starts as zeros. If Bald reuses the old one, it clears what it does not write.
- An ordinary link takes none of the [exits](../verification/LinkRoutesMir.lean), such as `-r`, bitcode or a repair of the last output.
- Nothing outside of the stages fails: files, memory, thread pools, and the limit of 16 rounds for sizes to settle.
- The check reads the calls and tests of each function, but not every argument. It relies on their types: only one call makes
  a `ResolveMid`, for example. Where two functions test one condition, it takes them to see the same value.
- Panics are left out, as in the other [control checks](aeneas.md#what-connects-the-proofs-to-rust).

**Assumptions about section GC.** Stage 82's claim, `Live`, will rest on these. No theorem says them about the Rust, since Aeneas does
not show threads:

- The threads of `Threads::follow_groups` take the steps of `Step` in [GroupThreads](../verification/aeneas/GroupThreads.lean), each
  from the start of its own group, and those of `drain_pre` the steps of `Drain.Step`. Both return when no thread and no
  list of sections is left. `groups_went` and `drain_went` then give what the proof of the fixpoint assumes.
- An atomic mark stays once it is set, and a later load on the same thread sees it.
- `Par::sort_unstable` sorts the waiting records, and `in_offset_order` the relocations of an `.eh_frame` section.

**Assumptions about the relocation scan.** `file_slots` in [ScanFile](../verification/aeneas/ScanFile.lean) is
about the shipped `scan_sections` for the x86-64 target:

- `scan_file_in` asks `link_classes` for the link's options, and the classes are then the ones of `build_rclass`
  (`classes_exact` in [ScanClasses](../verification/aeneas/ScanClasses.lean)). In a static link without an IFUNC
  nothing outside of `scan_sections` asks for a slot. The sections of a large file are scanned in ranges, whose results are joined.
- This is the ordinary scan. Only after an error does Bald scan again with `all_errors`, to list every refused relocation.
- `relas_for` gives the relocations of a section, and `section_bytes` its bytes (`Placed`).
- The parser of `.eh_frame` relocations (`bald-reloc-scan-eh-x86-64`) asks for no slot, and notes no more sites than
  the section has relocations.
- The flags and IDs of names fit the link (`Closed`): none is imported or may be taken over, each ID is in range,
  and GNU ld's rule for hidden calls in a position-independent executable is off.
- An empty section has no relocations. Every section is at least 32 bytes shorter than the address space and has fewer than 2^32
  relocations, a file has at most 2^32 sections, and the lists of sites have room for all relocations of a file.

**Assumptions about headers.** [HeaderClaims](../verification/aeneas/HeaderClaims.lean) proves `HeaderClaim` from
`Supplied`, for GNU mode only. Stream 85 should prove the first item, and stream 10 the second when it fills in `Stages`:

- `Given`, `Rowed`, `Labelled` and `Known`: the layout gives the headers the segments, sections and notes that the claims
  speak about. The table has room for its rows, which are at most 1170, and headers and notes end inside the file.
  `LayoutRows.rowed` derives `Rowed` from the proof of the layout, with a few assumptions left.
- `Made` and `Shaped`: the driver plans the end of the file with `bald-output-section-headers`, and writes the notes, the
  headers, the symbol tables and the section headers from the same layout. The symbol tables stay in their place.
  The contents of symbol tables are not covered, since the reference writes none. So `Made` allows many files, and Bald writes one of them.
- `write_notes` copies each piece of `notes` to its place, and `write_build_id` changes only the ID.
- `ehdr_bytes`, `phdr_bytes` and `shdr_bytes` give the bytes of the C structures. Rust tests compare them.
- `dynamic_links`, `relations` and `add_property` return. The first two choose fields that loaders ignore, and
  `add_property` adds as many bytes as the property has.

**Assumptions about relocated contents.** [ApplyClaims](../verification/aeneas/ApplyClaims.lean) (no example yet) proves `ApplyClaim` from
`Supplied`:

- The writer (`writer`). `JobWriter::run` writes through a raw pointer, which Aeneas cannot translate. For each section with
  fields it copies the input to the section's place, runs the relocation loop on the copy with `INSPECT` off, and returns the
  loop's error. It writes nothing else except padding that the reference reads as no-ops (`Padded`), and nothing else makes
  it fail. [The parts that translate](link-reference.md#relocated-contents) are proved: the jobs do not overlap, and
  the filler is whole no-ops.
- The tables (`Follows`, `Planned` and `listed` in `Loop`). The relocations of a section are the reference's fields, and `Section::new` got the
  values that streams 81 and 83 to 86 decided. For a static executable in GNU mode, `new_settled` and `static_known` prove the
  step from the file's own table to the loop. LLD mode, merged symbols and weak ones have no such theorem.
- `Lookups` returns what [the cache](../verification/aeneas/MergeLookup.lean) in `bald-output-apply-merge` answers for a merged
  symbol. `MergeState`, which connects them, does not translate.
- The plan (`Ready`): the fields of a section lie inside it, apart from each other, and their numbers have 64 bits. The file
  holds each section with fields, thread-local parts do not overlap, new entries have new names, and the plan
  has no part that the link leaves out. Streams 83 and 84 should prove these with the reference's own checks.
- The functions that write the text of an error return (`Speaks`).
- No field is one of [those where Bald takes more than the reference](link-reference.md#relocated-contents) (`Strict`). For them
  `ApplyClaim` is false, so whoever joins the claims has to exclude them or change the reference.

**Assumptions about the thread-local block.** `template` in [TlsStage](../verification/aeneas/TlsStage.lean) takes these as
given. Stream 85 should prove the first three:

- `Lanes`: thread-local output sections have addresses of their own below 2^47, equal to their load addresses, with
  zero-filled ones last. One LOAD holds all of their file bytes. Each address is a multiple of the alignment.
- The LOADs are `Sound`, in order, and end inside the file. `LoadStage` proves this for a default layout.
- `Kept`: the driver passes its output sections to `tls_layout_in` and keeps the header that it returns. It drops the header if
  `has_tls_sections_in` found no section before the layout. For ordinary links this never drops a block (`TlsStage.reserved`, used in
  `LayoutOrdinary.claimed`), if the bytes of each thread-local section come from inputs (`Threaded.filled`).
- `Plain`: in LLD mode, no thread-local output section has inputs but no contents. LLD then writes an
  empty `PT_TLS`, and the reference writes none.

**Assumptions about symbol values.** The theorems in [GlobalValues](../verification/aeneas/GlobalValues.lean) say what
`resolve_general` gives if it returns. They are about x86-64, and not about IFUNCs, sections that Bald drops or labels in
`.eh_frame`. They leave open the functions that build symbol table rows, and `linker_value`, which reads a table of names.
[GlobalStage](../verification/aeneas/GlobalStage.lean) also takes these as given:

- `Assigned`: each symbol of a file has the value that `resolve_general` gives its global, unless section GC swept the global.
  `GlobalStage.assigned` derives this from the following, which is about code that Aeneas does not translate. `collect_global_records` calls
  `resolve_general` once for each global that is not swept, with its old value, and changes no other value (`Driven`).
  [A control check](../verification/aeneas/control/GlobalRecordInputs.lean) covers this loop, but no theorem joins the two.
  `SymbolLayout::values` then finds a value by the number of the global. Before the loop, `prepare_globals` gives each COMMON symbol
  in the table `commons` the address of its place. Stream 85.
- `Live`: section GC sweeps no global that a field or the entry uses. `Linking.unswept_uses` in
  [LiveGlobals](../verification/aeneas/LiveGlobals.lean) (no example yet) proves it for static links, from the claim of stage 82 and `SweepsGlobals`.
- `Interned`: no two globals share a name, and each symbol of a file has the global of its name. `Whole.single` and `Whole.names` in
  [BindNames](../verification/aeneas/BindNames.lean) prove it. Stream 81.
- `Numbered`: section numbers fit in 32 bits, no two sections with contents share a new number (`Moved.own`), and the
  reference defines no name of `commons` in an input section. [ArrangeClaims](../verification/aeneas/ArrangeClaims.lean) proves it (`numbered`)
  if Bald's tables are `Rowed`: rows only for sections with contents that Bald keeps, and `commons` only for COMMON symbols. Stream 83.
- `own`: each name that Bald defines itself is one that the reference refuses to take as zero (`LinkReserved.ordinary`).
  [BindFinish](../verification/aeneas/BindFinish.lean) proves it for the globals that `settle` leaves (`finished`). Left is to
  carry it over to the globals of stage 85, which are another translation. Streams 81 and 85.
- `Located.sections` (`Seen`): the finished tables lead from a definition to its symbol and the row of its section, which is neither dropped
  nor unwind records, and the symbol is no IFUNC. `section_sym_value` then gives the address of the definition, which
  [SymbolStage](../verification/aeneas/SymbolStage.lean) proves from the tables of stages 83 and 84 (`whole_of_spots`,
  `entry_of_tables`) for the same function in another translation. `GlobalStage.seen` proves the rest. Stream 85.
- `Located.chosen`: a name that Bald defines itself, such as `_end`, has Bald's value in the reference too. `GlobalStage.chosen` derives it
  if each such name that the reference defines comes from its options. The reference chooses these names before the
  layout gives them values. [LinkReferenceNamedValues](../verification/LinkReferenceNamedValues.lean) proves that any other values
  lead to a choice with the same sections (`Named.Resolves.revalue`), and `values_exist` and `valued` give it those of Bald.
  All of this is about names in use. If only dead code names `__start_x`, the reference makes it zero, and Bald the address of the
  section x. `values_exist` assumes that no name in use is both one of Bald's own and either in `--defsym` or one that the
  reference makes zero. GNU mode has `_end`, `_edata` and `__bss_start` as its own names even with `--defsym`, and `Asks` does not leave that out.
  `PlacedNames.placed` proves `Named.Placed`, that the values serve their purpose for all names together. It needs right edges
  (`EdgeStage.edges`) and rows of sections (`NamedBounds.spans`), and `Given`: the names have the edges of `ImageEdges::value`, a segment loads the
  header if a name stands for it, and the two ends of an empty range are one address below 2^47. It also assumes that no unwind
  records are writable or bounded by such names. Stream 85.
- [GlobalWitness](../verification/aeneas/GlobalWitness.lean) has a real object that meets all hypotheses of `GlobalStage.taken` and `chosen`
  together. There is no such example for `values`, which also needs a layout.
- For `GlobalStage.entry`: some input file defines the entry symbol, in code that is not merged. `GlobalStage.taken` proves
  that the program starts at the value of this symbol, if `finish` in `bald-layout-assign-finish` finds a global of
  that name and takes its final value when it has a definition (`Entered`). For the second part,
  [FinishEntry](../verification/aeneas/FinishEntry.lean) proves for every kind of output that a defined entry has the value of its
  global. Left are the call itself (stream 85), and that `Resolution::lookup_idx` returns a global of the name that it gets: this is
  about the table of a shard, like `Lawful` (stream 81).

[EdgeStage](../verification/aeneas/EdgeStage.lean) takes these as given for `_end`, `_edata`, `etext` and `__bss_start`:

- `Usual` and `Image`: the order of the sections. Nothing that the file stores follows `.bss`, code is in
  one run, and there is no large data. Streams 83 and 85.
- `Split`: where the names come from. For an x86-64 image with data in GNU mode, without a script, large data or an address
  that an option chose, `prepare_globals` takes all of them from `edges::proved`, and `EdgeStage.proved_split` derives `Split` from it.
  `edges::placed` lists the sections of the image, and `EdgeStage.image_taken` derives `Image` from it if no option chose the address
  of a section. Still taken as given: that `prepare_globals` calls `edges::proved` with this list and the `.bss` of its table of names, and `end_value`
  with the end; that the image has stored data that RELRO does not protect (then the last initialized section is writable: `last_written`, `LayoutEnds.writes_late`); and that `.bss`, if it has bytes, is the first section
  of that name, and otherwise nothing is zero-filled (`Described`). It also asks for stored data behind RELRO (`Stocked`). `Split` also covers links
  without it, but the function returns nothing for them if the last initialized section is read-only. If the file stores `.bss`,
  `edges::proved` keeps the values of the general code (`ImageEnds.proved_stored`), which puts `_edata` before `.bss`. In these cases, and for an image
  without data, `Split` stays an assumption about the general code, such as the call of `Cursor::empty`
  ([EmptyData](../verification/aeneas/EmptyData.lean)). Stream 85.
- `Sits` and `Rests` follow from stages 83 and 84 for an ordinary link ([EdgeParts](../verification/aeneas/EdgeParts.lean)).
  Its `spots` also gives the fields `aligned`, `carried` and `apart` of `Addressed`. Both use `Fits.memory`: the output section of
  a part takes memory, and is thread-local only if the part is. `Kept.lodged` in [SharedSections](../verification/aeneas/SharedSections.lean)
  proves this for the sections of Bald's binners, and stage 84 still assumes it of the section of a merged name (`Names.output`). Bald and LLD refuse
  a link that mixes thread-local data with other data in one output section, and GNU ld takes it. The claim leaves such links out
  (`Separate.threads` and `Separate.commons`), so Bald may refuse them.
- The values for the ELF header, which only names such as `__ehdr_start` need.

[A test](../crates/bald/tests/elf_default_layouts/edges_like_the_proof_assumes.rs) computes `Usual` and `Split` for static,
position-independent and shared links. Open: `Edges` in LLD mode, which the claim leaves out.

[LocalStage](../verification/aeneas/LocalStage.lean) does the same for local symbols of files without IFUNCs, whose values
`visit` in `bald-layout-local-value` stores: `value` gives each the address of its definition. It takes as given that the driver calls `visit` with
the finished tables for each local symbol, and what the tables say about the symbol (`Described`): the row of its section, a merged
section whose entry `section_sym_value` finds, or no section for an absolute symbol and the first one of each table.

**The four parts together.** `ValuedStage.symbols` ([ValuedStage](../verification/aeneas/ValuedStage.lean)) derives what
[AddressedStage](../verification/aeneas/AddressedStage.lean) asks about symbol values (`Valued`), from the assumptions above. `Locals` says what the
driver does for local symbols. `PlacedNames.placed` gives `placed`. No example shows yet that all hypotheses of `symbols` can hold
together, which needs a whole link with a layout.

**Assumption about names.** Bald's tables compare the length and a 64-bit hash of a name, never the
name itself. The keys of the hash are random for each link. So the theorem is about links in which no
two names share both (`Clear` in [BaldStages](../verification/aeneas/BaldStages.lean)).

**Assumptions about binding names.** Stream 81 should remove the first four, and stream 75 has to help with
the first two, since Aeneas does not translate this Rust yet:

- The table of a shard ([region.rs](../crates/bald-resolve-walk/src/region.rs)) numbers a symbol and finds its global by
  its place alone, and only the walk changes a global (`Lawful` in [ShardWalk](../verification/aeneas/ShardWalk.lean)). It
  uses atomics and uninitialized memory.
- The questions about the script, sections and libraries of a link ([around.rs](../crates/bald-resolve-bind-undefined/src/around.rs))
  find no library when none is given (`Static.alone` in [UndefinedNames](../verification/aeneas/UndefinedNames.lean)). The
  theorems hold for any answers about sections. They do not say that `__start_X` is defined exactly if a section `X` exists.
  For regular GNU inputs without archives or placement scripts, [finds](../verification/LinkMarkerBinding.lean)
  relates pending marker requests to raw section names before GC. [LinkMarkerSearch](../verification/LinkMarkerSearch.lean)
  covers cancellation, prefetch and the wide collector. The external `present_in` implementation and the correspondence
  with the pending queue remain to be proved.
- The list of candidates that `bind_all` gets has no number twice. This is proved for the names of the shards
  (`candidates_exact` in [ShardLists](../verification/aeneas/ShardLists.lean)). `resolve_finish` appends the numbers of the
  names that it adds, which are higher. That step is not translated.
- The index of names (`NameIndex` in [bald-resolve-names](../crates/bald-resolve-names/src/lib.rs)) finds a name exactly if
  it was added, and a stored name keeps its bytes (`Finds` in [AssignedNames](../verification/aeneas/AssignedNames.lean)).
  The index is a hash table, and the bytes are kept behind a raw pointer.
- `Objects` and `OneObject` in [BindObjects](../verification/aeneas/BindObjects.lean) assume about each file: the command has
  no --wrap, and no global name has a symbol version. Both linkers dropped the same sections, no definition lies in a section
  with SHF_EXCLUDE or in a table, and no long section number is zero.
- [NamesOccur](../verification/aeneas/NamesOccur.lean) proves that the occurrences of a shard list its names in the order of each
  file and that numbers agree exactly for equal names (`Occurs`), for links without `--wrap`. It assumes that
  [region.rs](../crates/bald-resolve-walk/src/region.rs) reads back what the first pass wrote (`Reads` there), since the numbers are
  atomics, and that the numbers of names with a key are right (`Split`), which only
  [a model](../verification/aeneas/LinkKeyIntern.lean) proves. `resolve_phase1` itself, which calls the loops for each file, is
  not translated.
- `discards_exact` in [BindDiscards](../verification/aeneas/BindDiscards.lean) proves that both linkers drop the same sections with
  COMDAT groups. `GroupFiles` there lists what it assumes about the objects: no two signatures share a hash and length, no signature
  has a symbol version, and a group lists only sections with contents and their relocation tables. The load ranks must be right
  where they can decide a winner (`InOrder` in [BaldStage](../verification/aeneas/BaldStage.lean), for stage 80), and links with
  `.gnu.linkonce` sections are left out. `dedup_linkonce`, for these, is not translated. Nor is the part of `dedup_comdats` that
  starts the shards and fills the masks, or the loop over the files in `drop_link_order_dependents`. What this one does to a file
  (`drop_followers`) is proved. The number of dropped bytes that it adds up is not.
- The hash table of a shard finds a name by its hash and length exactly if it was added, and storing a symbol's number
  changes no other symbol (`Finds` and `Listed` in [NumberedNames](../verification/aeneas/NumberedNames.lean)). The numbers
  are atomics in the occurrences.
- In a static link without a script, versioned names, `--just-symbols` and `--defsym NAME=SYMBOL`, the other steps of
  `resolve_finish` ([steps.rs](../crates/bald-resolve-run/src/steps.rs)) leave the names and their numbers alone (`Idle` in
  [OrderedNames](../verification/aeneas/OrderedNames.lean)). With `--defsym`, the step that joins `foo` and `foo@V` runs even
  if no name has a version. The step `bind` there calls `classify`, which is assumed to hand the names that nothing defines
  to `bind_all` and to change nothing else about definitions (`Handled` in [BindFinish](../verification/aeneas/BindFinish.lean)).
- `merge_mid` in [bald-resolve-run](../crates/bald-resolve-run/src/lib.rs) starts these steps with the globals that the walks over
  the shards left (`Merged` in BindFinish). It is not translated.
- `reference_lost_strong` in `bald-resolve-bind-undefined`, which runs before it in GNU mode, changes only the references
  of names. It is not translated.

**Assumptions about reading objects.** The [theorem](aeneas.md#small-crates-from-one-catalog) about
`object_file` takes these as given:

- `Layouts`: rustc gives `Ehdr`, `Shdr`, `Sym` and `u32` the layout of the C structures, and `bytemuck` casts
  bytes to them only if they hold whole records. The host is little-endian. The proof about relocations takes the same for `Rela`.
- `Unmarked`: two padding bytes of `e_ident` do not have the values that Bald gives them in images that it converted.
- `Blames`, `Quiet`, `QuietTables`, `QuietClasses` and `QuietContents`, about functions that are not translated: which of them return, and what
  their errors mean ([list](link-reference.md#reading-objects)). Only `complete` needs these. They hold together in [an example](../verification/aeneas/ObjectWitness.lean).
- `Beside`: the scan and the relocation loop get the rows that `relas_for` returns.
- `Ids`: `SectionId` is a transparent `u32`, so a cast from the words of a group keeps their values.
- The arena returns the slice it was asked to keep or copy. Bald's `LinkStorage` does this with unsafe code.
- Functions left arbitrary return without changing what the parser holds. The borrow checker
  ensures this, since they receive shared references or values that no theorem mentions.
- `c_str_hash2` finds the end of a name, and its hashes depend on the bytes of the name and the keys of the link (`Names`).
- `object_parse_impl` only boxes the result, and the archive and LTO routes before it pass on the bytes of the file.

**Assumptions about packing input sections.** [ChunkPlaces](../verification/aeneas/ChunkPlaces.lean) proves
`ChunkLookup::place` for one file, and [PackedInput](../verification/aeneas/PackedInput.lean) that `pack_section` gives it the flags,
type, size and alignment of the section's header, and in `wx` the flags that the output section takes (`FileRuns.Takes`). Assumed:

- A file has fewer than 2^32 runs. Each starts with a section of its own, and Bald numbers sections with 32 bits.
- The `SmallVec` of runs behaves as a slice that grows at its end, and `hashbrown` finds the newest entry of a key.
- [PackedInput](../verification/aeneas/PackedInput.lean) and `ChunkPlaces` use two translations of `place` and its types. They mean
  the same Rust function.

**Assumptions about arranging output sections.** [ArrangeClaims](../verification/aeneas/ArrangeClaims.lean) proves
the first part of `ArrangeClaim` for one link (`whole`) from `Ran`, for GNU mode. No theorem says these about Bald's `arrange` yet.
[A test](../crates/bald/tests/elf_default_layouts/arranged_like_the_proof_assumes.rs) checks on static programs those that a link map
shows. It has a copy of the conditions, so change both together:

- It runs the proved loops: `StoreGnu.gnu_laid` for the binners, `ConstructorSort.sort_exact` for arrays, `OffsetAssign` and
  `CommonPack` for offsets. It gives no output section a new number.
- Each input has a row with its section and its slot (`rows`). [TableRows](../verification/aeneas/TableRows.lean) derives from it that
  later stages find the place that the proof means. The rows come from these places:
  - Parallel binner: [PlacedClasses](../verification/aeneas/PlacedClasses.lean) proves that `place_class` turns the slot of a section
    into its row. Assumed: `active.iter().for_each(..)` in [parallel.rs](../crates/bald-layout-bin-core/src/parallel.rs) calls it once for
    each placed section, and the 12 bytes of a class are read as those of a placement. A `for` loop, which Aeneas translates, costs
    three instructions per file.
  - Serial binner, for fewer than 8,192 sections, `-r`, `--unique` and SHF_GNU_MBIND: [SerialRows](../verification/aeneas/SerialRows.lean)
    proves that `write_row` in [lib.rs](../crates/bald-layout-bin-serial/src/lib.rs) writes the row of the section, and that after all files
    each stored input has the row with its output section and offset (`serial_exact`). Assumed: the closure `assign` calls the proved
    lookup, `store` and `write_row` with the same section and offset, and the loops of `classify` and `run` come to each section once.
    `write_row` costs no instructions. Moving `store` with it, or the fields of `Stored`, to functions costs up to 25,000 in an ordinary
    link of 7,000 sections and up to five for each section with `--unique`. Stream 75 translated `assign` alone with the pin
    e2526a50. No entry has it yet. Lean accepts `or_insert_with` since the pin eee0d719.
  - Sorts: [LaidOut](../verification/aeneas/LaidOut.lean) proves that `lay_out` (constructors) and `lay_out_reordered` (`.text` in GNU
    mode, `--sort-section` and the like) give each input of their list the offset of `offsets::assign` and change no other row.
    [SortedRows](../verification/aeneas/SortedRows.lean) derives from it that these are the slots (`rows_sorted`). [GnuTextSort](../verification/aeneas/GnuTextSort.lean)
    proves that the list for `.text` has all inputs of the output section, each once with its offset, in ascending order, before the sort by
    name (`inputs_exact`, `held_iff`, `held_once`). Its model of `par_flatten` joins the lists of the files. [TextNames](../verification/aeneas/TextNames.lean) proves that
    `sort_by_name` keeps these inputs and orders them by a key of the name, and inputs with one key by offset, file and section
    (`names_exact`). For
    constructors, [ConstructorLists](../verification/aeneas/ConstructorLists.lean) proves that `add_inputs`, from empty lists, gives each output section exactly
    its inputs in the order of the link (`lists_exact`), and `ConstructorSort.sort_exact` how `sort_gnu_inits` orders them. Assumed: `priority_inputs` has
    every constructor once, and `sort_init_priority` (which makes the empty lists) and `gnu_text::sort` pass the lists on. The lists of the other callers are assumed, too. Aeneas can't
    translate `sort` before a pin with 3da21a03. The fork's ad17d64c translates all of `sort_init_priority` if entry `layout-bin-ordering` has `labels = true`,
    includes `bald_layout_bin_order::_` and `bald_layout_placement::_`, and has `sort_unclaimed_inits`, `sort_inits`, `input_name`, `input_geometry` and
    `assign` as opaque. Without the bodies that write the rows, Aeneas refuses the loop with a misleading error about nested borrows. Nothing is proved about it yet. `geometry_exact` proves that the size and alignment are those of the section's header, for
    links that delete no bytes from sections and inputs that were not compressed. `place`, for ordering files, and `apply_link_order`
    pair the inputs themselves, and this is assumed.
  - 4,096 or more offsets of SHF_LINK_ORDER sections: the parallel loop with `rows[section.section().index()].offset = offset` in
    [lib.rs](../crates/bald-layout-bin-ordering/src/lib.rs) is assumed as a whole.
- The COMMON symbols of a section are one block, and `s.commons` has their offsets from the end of the section on (`blocks`).
  [CommonBlock](../verification/aeneas/CommonBlock.lean) proves that `append_block` gives these offsets, ends the section behind the block and
  raises its alignment (`block_exact`). Assumed: `allocate_block` only calls it in GNU mode, on the section that `common_output` returned.
  Aeneas can't translate `allocate_block` because of its parameter `placements`. [CommonRows](../verification/aeneas/CommonRows.lean) derives
  the places from the offsets. The note for a build ID has the place of its section.
- The tables have rows for sections with contents and for COMMON symbols only (`Rowed`). `ArrangeClaims.numbered` derives from it that
  no two rows are about one section, which stage 85 needs (`Numbered`).
- `Means`: the binners get the name, flags, type, size and alignment of each loaded section. `pack_section` does this in the parallel
  binner for an uncompressed section (`PackedInput`). Compressed sections and `Place { .. }` in the
  closure `classify` of the serial binner are assumed. [OrphanNames](../verification/aeneas/OrphanNames.lean) proves that
  `default_orphan_name` gives every name the output section of the reference. Assumed is that both binners pass on its result (`Titled`),
  that no `.ctors` comes from a `crtbegin.o` or `crtend.o`, and that the command has no `-z keep-text-section-prefix`. With that
  option Bald puts `.text.hot` apart. The startup files of GCC 13 have no `.ctors`, and gcc and clang don't pass the option for a plain
  C program, but nobody has counted this for the survey's links one by one. SHF_GNU_MBIND is left out.
- `Separate.spare`, a condition of the claim, asks for equal permissions in an output section with `--gc-sections`, also of sections that
  every linker drops. That excludes nothing in practice: no survey link fails it (only 36 freestanding ones reach it), and in the static
  libraries of an Ubuntu system, libstdc++ and Rust's standard library no section shares its output section with one of other permissions.
  What GNU ld and Bald keep beyond the reference comes from notes outside memory: in a static Rust program, glibc's `.note.stapsdt`
  refers to 122 sections (81 KB) that nothing else needs.
- [ArrangeWitness](../verification/aeneas/ArrangeWitness.lean) shows with two small ELF objects ([LinkShared](../verification/LinkShared.lean)) that
  these assumptions can hold together. The objects share `.text`, `.data` and `.bss`, a COMMON symbol joins `.bss`, and the reference leaves out an
  empty `.bss`. `example_runs` gives `Ran` for every program that the reference can select for this link, and `example_holds` derives Bald's layout from it. The
  request is the one of the command `-static -o out a.o b.o`, and [LinkSharedAsks](../verification/LinkSharedAsks.lean) proves `Asks` and that the reference links it. The example has no constructors, merged sections or unwind records, and nobody ran Bald's `arrange` in Lean for it.
- [BoundWitness](../verification/aeneas/BoundWitness.lean) does the same for a link where the linker defines `__init_array_start` ([LinkBound](../verification/LinkBound.lean)).
  `example_bound`: the binners have exactly the inputs between the two names (`Ran.array_inputs`, `Ran.ordinary`).
- [PlacedWitness](../verification/aeneas/PlacedWitness.lean) adds the addresses for the same link: `placed` proves everything that the claim assumes about Bald up to its
  layout, together and from the bytes of the files (the command, the parsed objects, the names, the sections, what is merged and the addresses). The stages of the
  example are functions that return these results, so it doesn't show that a run of Bald gives them.
- [OutputWitness](../verification/aeneas/OutputWitness.lean) adds a file of 8,194 bytes for the same link. `complete` proves everything that the claim assumes about the
  results of Bald's stages, and `meets` that the claim accepts the file. The file is written out in the example, not made by Bald.
- LLD mode is open for the whole stage: `ArrangeClaims` is about GNU mode.
- **Links with two empty sections of one name at the same offset are left out**, for example two objects that each have an empty `.data`. Most objects of an assembler have one, so this is most ordinary links.
  `BinDelivers.Kept.once` asks that all stored inputs are different parts, but `StoreInput.Place` doesn't say which file an input is from, so the two are equal. `ArrangeWitness` has no such pair.
  The branch `claude/stream-147-source` repairs it: `StoreInput.Item` gets the file and the section (`source`), and `EmptyTwins` is an example. The entries `layout-bin-serial` and `layout-note-groups` are proved
  there in both overflow modes. Their mutants haven't run with it. The branch `claude/stream-133-source` adds the field's values in `DriverClassifiedFeeds`, `DriverNoInterpreterPair` and `DriverPcHostsFiles`, and
  entries of the `driver` catalog for the `Driver*` modules that build on `StoreInput`. Left to do: prove these entries. The first run stopped because `DriverPcCombine` imports `DriverPcCombineMir`, which only
  a script that no job runs makes.
- Merged sections and the note for a build ID go to the output section where GNU ld puts them (`others`, `near`, `added`). A section of the binners gets
  `SHF_ALLOC` or `SHF_TLS` later only from such a part (`Made.marks`). One without inputs of the binners has both as its part has them (`added`).
- COMMON symbols go to the output section called `.bss` (`commons`). This is `common_output` in
  [lib.rs](../crates/bald-layout-bin/src/lib.rs), which calls the proved `get_or_add`. [SharedSections](../verification/aeneas/SharedSections.lean) derives from it that
  they meet the inputs that GNU ld puts there. That this section is writable and has room for them is assumed (`added`).
  LARGE_COMMON symbols of the large code model are left out (`small`): Bald makes an input of its own for them.
- The binners go through the files in order, and through the sections of each file (`visited`). [CommandOrder](../verification/aeneas/CommandOrder.lean)
  derives from it that constructors and the pieces of `.init` and `.fini` keep the order of the command line. For the serial binner these are
  the loops in `run` and `classify`, for the parallel one `ChunkPlaces.in_order` and the loop over `file_bins`.
- Nothing sorts `.init` and `.fini`, as `place` in [lib.rs](../crates/bald-layout-bin-order/src/lib.rs) skips these names (`unsorted`). No
  constructor and no piece of `.init` or `.fini` is merged (`held`, `whole`).
- Bald drops a section whose group lost, a section with SHF_EXCLUDE and unwind records before it bins the others (`wanted`). In
  `classify` in [lib.rs](../crates/bald-layout-bin-serial/src/lib.rs) these are `comdat_dropped`, `section_disposition_in` and `Item::EhFrame`.
  [LeftOut](../verification/aeneas/LeftOut.lean) derives from it that the reference leaves out only empty inputs, inputs that are neither
  writable nor executable, and those that only GNU ld keeps with `--gc-sections`. [SharedSections](../verification/aeneas/SharedSections.lean) derives from this
  and from `Separate`, a condition of the claim, that these inputs add no permission, that a section has its usual permissions,
  that the pieces of `.init` meet with nothing else beside them, and that thread-local data has output sections of its own. The binners
  also check the last one ([ThreadSections](../verification/aeneas/ThreadSections.lean), [RunKinds](../verification/aeneas/RunKinds.lean)).
- `meant` has the name, flags and size that the reference reads (`described`), and is the part of the program if there is one (`own`).
  This only says which part an input stands for.

**Assumptions about the binner's table of recent names.** `Honest` in [RunLookup](../verification/aeneas/RunLookup.lean) says that
two names of a link at one address with one length have the same bytes, and that no name is at address 0. The names are slices of input files,
of constants and of memory that is freed only after binning. It also says that a `HintedName` stands for the bytes that it was made
from. `gnu_section` and `lld_section` in [runs.rs](../crates/bald-layout-bin-serial/src/runs.rs) use nothing else about addresses.
Until 2026-12-30 `Honest` said this of all names that there could be. That is false, so what followed about the parallel binner was empty.

**Assumptions about merged strings and constants.** The [theorems](aeneas.md#merged-strings-and-constants)
are about single functions. Stream 84 should remove the last of these:

- From 65,536 fragments on, unless most are distinct, Bald takes two strings for equal if their two hashes (117 bits) and
  lengths are equal. It never compares the bytes, so the theorems are about links without such a collision.
- `hashbrown`'s `entry` finds an entry that the closure accepts, or inserts the new one and keeps the others. It returns (`Finds`), and so do the hash functions (`Hashable`).
- `scan_merge_string_hash` finds the first zero and returns the hashes that `merge_hash` and `merge_hash2` give, and
  `wide_zeros_16` marks the zero units of 16 bytes. [SimdMerge](../verification/aeneas/SimdMerge.lean) and
  [SimdWide](../verification/aeneas/SimdWide.lean) prove this in a translation of their own. What is assumed is that both translations mean the same function.
- A new allocation is a list of zeros, a `Vec` that moves into the arena keeps its elements, and a prefetch does nothing.
- Each result is stored once, by one worker, and read after the shards have joined. On the grouped route the rows go through
  `SharedMut`, and [places_apart](../verification/aeneas/MergeGroups.lean) proves that no two fragments share a slot.
- `fill_all` in `bald-layout-bin-merge-parts` cuts the records with `split_at_mut` by shard and then by part, as its model does.
- In `dedup_named`, a result word is what its writer stores (`hashed_words`, `exact_words`), an estimate of a table's size only sizes it, and the model
  leaves out the writes that are recorded for the output (`merge_hashed`, `merge_exact`).
- The parser checked where each section lies in the file, `is_mergeable` that its alignment is a power of two, and a decompressed section
  has the size and an alignment like this in `Overrides` (`Sectioned` in [MergeHeader](../verification/aeneas/MergeHeader.lean)). The two translations of `read_header`, one
  for `merge_names` and one for this proof, mean the same function.
- `NameInputs::read_all` runs `read_chunk` once for each chunk of `NAME_CHUNK` inputs, with that chunk's part of the three slices, and collects the
  results in order. The model in `[layout-bin-merge-names.models]` does this one chunk after the other. It stands for the zipped `chunks_mut`,
  `enumerate`, `map` and `collect` in Rust, which Aeneas rejects because the slices hold borrows.
- `dedup_frags` calls `merge_names` and then `dedup_named`, with its own sections in both, and `prescan_grouped` does the same with `scan`, `merge_names` and `dedup_grouped`.
- [finish_ends](../verification/aeneas/FinishWhole.lean) is about `finish_merge_dedup` as a whole. It returns, and if there is no error, the result is as `Whole` says. It assumes:
  - `get_sec` and `get_default_sec` return a section of the name that they are asked for, either one that is there or a new, empty one at the end
    with a power of two as its alignment (`Finds`). `get_exact` in [OutputLookup](../verification/aeneas/OutputLookup.lean) proves this for both, in a
    translation of its own and without a linker script. What is assumed is that the two translations mean the same function;
  - `take_small_data` changes nothing. It returns at once unless the first file is for RISC-V;
  - from 65536 strings on, `deferred_tables` leaves the tables of sections that are not loaded, such as `.comment`, for later. It has a model, not a translation,
    and nothing is said about the rows that such a table gets on its first use;
  - `rebased_tables` is `rebase_tables` on a table that the caller gives away. Its model says so, and its body is that call;
  - what `dedup_named` and `merge_names` return is as `Handed` says. `handed_of_deduped` in [MergeHanded](../verification/aeneas/MergeHanded.lean) derives this from
    their theorems, if no output section has 2^62 bytes of ordinary contents. The translations of the three functions have a
    `PreDedupN` or `MergeNames` each, and `SameHanded` and `SameNames` say that these are the same. No section is GNU MBIND;
  - to return, it needs what `Ready` says. `follows_default`, `entry_size`, `too_large`, `oversized` and `plan_writes` have no translation and return
    (`plan_writes` for section numbers in range), and `oversized` gives the number of a name. The placements of the inputs name their places in the list, and no
    placement has an offset of 2^63 or more. No theorem hands these on yet. `routes_of_deduped` and `routes_of_grouped` derive the rest (`Routes`). On the ordinary route, they
    ask that an input and its representative have the same name.

  It says nothing about the writes that are recorded for the output (`plan_writes`), and nothing about where ordinary contents go that don't fit below 4 GiB
  before the merged ones (`append_tail` moves their placements).
  [FinishWitness](../verification/aeneas/FinishWitness.lean) has a small link that meets all of this. Later steps only make the sections larger, which
  [names_of_whole](../verification/aeneas/MergeStageFinish.lean) takes as given.
- On the grouped route, `room` returns as many records as it is asked for. In the parallel loop of `place_shards`
  - each of the 32 shards runs `Shard::place` once, and changes only its own shard besides the table (Rust checks this: each closure has one `&mut Shard`);
  - all of them write into one table through `SharedMut`, which Rust does not check. No two of these writes may meet: a fragment belongs to one shard, which writes only
    slot `frag_start[input] + fragment`, and by `places_apart` no two fragments have the same slot. The slots are inside the table, since `frag_start` ends with its length;
  - no shard reads the table, so it does not matter in which order they run, and Rayon's join makes all writes visible to what follows.

  The model therefore returns any table and shards such that every shard's `place` returns the shard, and each row that it wrote is still in
  its slot. It says nothing of slots that no shard wrote. By `SharedWrites.settles` ([SharedWrites](../verification/aeneas/SharedWrites.lean)), every
  interleaving of writes to separate slots leaves such a table, the same one each time, so this holds for the real one, too. It remains assumed that threads without conflicting
  accesses behave like some interleaving, as Rust's memory model says. The Rust test `shards_share_a_table` and the case `ShardPlaced` compare it with one run of four threads.

- A section of a linker script's block may have at most 2^32 - 2^27 bytes in `dedup_in_batches_sound`, because a group
  counts its fragments in 32 bits.

**Assumptions about unwind records.** [FrameClaims](../verification/aeneas/FrameClaims.lean) proves `UnwindClaim` from
`Supplied`. These are facts about Bald's own code. Stream 88 has proved `sizes`, `Records`, `Stored`, `Writer` and `none` from
smaller facts. Still assumed are `solid`, that the stages call `collect_with_policy` and `write_eh_frame` with what layout passed on
(`Shipped`, `Passed`), what both read from the input files (`Read`, `Serves`, `Whole`), and `Shared`, `Same` and `Called` below.
No theorem covers a link with an index in ordinary mode, PLT records in this stage, wide tables or incremental links:

- `sizes`: the collector succeeds for inputs that the reference links. `FrameOrdinary.sizes` proves this for both modes, if the stage calls
  `collect_with_policy`, that reads sections which the reference takes (`Read`, `Taken`), and there are fewer than 2³² sections and records.
- `Records`: with an index, it passes on one FDE for each live function, each after its CIE, in a form that
  the reference accepts (proved for `collect_with_policy` in `reference_records`). The layout reserves exactly the room for the records and their index, below 4 GiB.
- `Stored`: the image gets what the translated functions return, the records and then the header for the sorted table.
  [FrameStored](../verification/aeneas/FrameStored.lean) proves this for `write_eh_frame`, under the assumptions below.
- `solid`: no function with an unwind record is in a mergeable section that Bald divides. Compilers make no such sections.
  With this, [FrameApart](../verification/aeneas/FrameApart.lean) proves that no two functions overlap at Bald's addresses,
  because the reference refuses overlaps within an input section.
- `Writer`: the writer changes the image only through slices of its two sections. It succeeds exactly if all distances
  of 32 bits fit, and both ends of each lie in the program. `FrameJoined.joined` proves this, `Records` and `Stored` for a link with an
  index and at least one live function, `FrameHeadless.unindexed` proves `Writer` for one without an index, such as the one of `gcc -static`,
  and `FrameBare.bare` for one that has nothing to write. They assume that the stages call `collect_with_policy` and `write_eh_frame` as
  `Shipped` says, that layout passes the collector's records on (`Passed`; `FrameAttach.keeps` proves it for `attach_eh_frame`), and what both read from the input files (`Read`, `Serves`).
  In ordinary mode, the reference only checks the records of the inputs and leaves them out. `FrameOrdinary.ordinary` proves `Writer` there. It
  assumes that the command asks for no index, since the reference always takes runtime mode for one. If the inputs have end marks but no live record,
  the output section gets four zeros. `FrameHeadless.marked` proves `Writer` for that, also only without an index.
  The stage gets the file as a slice, so it only has to succeed for a file of at most `usize::MAX` bytes, and returns nothing for a larger one
  (`FrameShipped.Calls_`). `HeaderClaim.extent` says that the file of a link is no larger. Stage 87 has the same limit.
- `none`: if no function is live, the index is empty or missing, as the reference allows.

These say more about single steps:

- `ObjectFile` gives the collector the bytes and relocations of each input section (`Read` in
  [FrameCollected](../verification/aeneas/FrameCollected.lean)). Then `collect_with_policy` is proved to return the reference's live
  records.
- `FrameStored.stored` follows `write_eh_frame` to the bytes of the file, on any number of threads and without an incremental
  link. It takes from the layout that both sections have room in the file and don't overlap (`Settled`). Bald reserves four bytes
  for the terminator and never writes it, so the section has to hold zeros before (`Fresh` in
  [BaldStageOutput](../verification/aeneas/BaldStageOutput.lean)). `BaldJoin` proves that it does. Each translation has its own copy of the functions it calls, so `Same` says that
  the copies of `write_records` and `bald_eh_frame_hdr::write` do the same.
- `Shared` in [FrameThreads](../verification/aeneas/FrameThreads.lean) is about two functions that have no translation: the number of
  threads, and `materialize`, which gives a thread its bytes.
- `FragContext::open` gives the writer the same bytes and relocations of an input section. The table of symbol values has the
  address of kept code for its section symbol, and that section is neither merged nor shortened (`Serves` and `Whole` in
  [FrameServed](../verification/aeneas/FrameServed.lean)). `FrameServed.found` proves the rest from this:
  the only relocation of an FDE is that of its code address, and the CIE in the output has the bytes of the reference's one.
  The static reference refuses inputs with exception tables (LSDA and personality pointers), so the claim does not cover them.
- `Sorts` in `FrameStored`, that the rows get sorted by address, follows from the proof about `sort_by_position` ([FrameSorts](../verification/aeneas/FrameSorts.lean)).
  That proof assumes that after the join of the scatter's threads, memory holds what each of them wrote. For the call, it is assumed that it is this function (`Called`).
- No live FDE has an empty range. The reference refuses such inputs ([FrameInputs](../verification/aeneas/FrameInputs.lean)),
  and Bald leaves those FDEs out of the header.

**Done when** one theorem covers a complete static x86-64 link and its
assumptions concern only the compiler, OS, libraries and translation tool.

## Stream 11: Incremental equivalence

Prove that an incremental Bald link has the same observable result as a
fresh reference link.

**Now:** the Lean repair is [proved equal to a fresh Lean link](link-history.md#incremental-elf-writes-in-lean)
for any edit history. Bald's own repairs are checked on recorded histories.

[Static repair tests](../verification/link_static_repair.py) run both the freestanding stages and
`LinkReferenceLinker -static` on x86-64. Equal literals distinguish the two layouts, and edits across
a 64-byte boundary check the system writer's store count. Repair now checks the meaning of the
image before finishing it, as a fresh link does. Without that check a malformed TLS relocation
could make only the repair publish a file.

[History.static_agrees](../verification/IncrementalElfWhole.lean) connects successful patches and full fallbacks
to the agreement clause of `SystemEquivalentIfFor` or a successful `Means` check. Each edit uses the published
file and the reopened notes, layout and name record. An initial fallback needs no valid old cache.
[Examples](../verification/IncrementalElfExample.lean) cover two one-byte patches and a fallback followed by a patch.
[Persisted.static_agrees](../verification/aeneas/IncrementalElfHistoryWhole.lean) carries the two patches through three
stream 92 cache images, retaining the static and fresh link obligations. The second patch reads the middle image.
The [examples](../verification/aeneas/IncrementalElfHistoryEdits.lean) use a byte sum and fixed layout. A damaged
seal, withheld patch or inconsistent owner breaks the corresponding premise.

**Next**
- Connect the persisted Rust cache to those records through stream 92 and justify input identity.
- Derive [name coverage](link-certificate.md#limits-and-reproduction) and write plans from the Rust paths.
  Certify the full link at the chosen layout.
- Show that the dispatcher always repairs or falls back and that a failed link preserves the old file.

**Done when** a theorem says that each successful static x86-64 incremental
link agrees with a fresh link, and any other outcome preserves the old
file or runs a full link.

## The other formats

Write a Lean linker for PE/COFF, WebAssembly and Mach-O like the
[ELF system linker](system-link.md). It takes the command that a compiler
driver passes, writes the file, then reads the finished bytes back and
checks them against a specification. A theorem says that every successful
link passed. The limits at the top of this document apply here too. LLD is
the reference: `lld-link` and `ld.lld` for PE, `wasm-ld` and `ld64.lld`.

**Now:** the [x64 PE linker](pe-linker.md), the [PE reader and table writers](link-pe.md), the
[PE relocations](pe-relocations.md), the [checker for PE runtime
tables](pe-runtime.md), the [Mach-O reader](macho-link.md), the [checker for
Mach-O images](macho-image-check.md), [Mach-O relocations](macho-link-relocations.md)
and the writers of
[WebAssembly](link-wasm.md) and [Mach-O tables](macho-tables.md) are finished. For
the rest, only shared types exist, in `CoreLink.lean`, `PeLink*.lean`,
`WasmLink*.lean` and `MachoLink*.lean` under `verification/`. The other input types
were tried on 2026-12-22 with throwaway readers on Clang 18 objects: PE for
x64, ARM64 and i386, Mach-O for arm64 and x86-64, and wasm32 and wasm64.
Counts of sections, symbols and relocations matched LLVM's tools. Some
output types (`*View.lean`) have only been compiled. Expect to correct them.

### Rules for these streams

- **Import, don't copy.** A format imports `CoreLink*` modules and its own.
  It never imports another format or an ELF module. When a second format
  needs something, move it into the core. If ELF already has it, ask for
  it from stream 12 instead of writing it again. `scripts/check-lean-formats.py --imports`
  checks the imports. Reviewing for copies is up to you and stream 13.
- **Stay in your files.** Each stream below lists the names it owns, where
  `*` stands for any ending. Tests are `verification/pe_link_*.py`,
  `wasm_link_*.py` and `macho_link_*.py`. Modules ending in `Main` or `Replay` become
  executables. The check finds modules and tests by name, so there is no list to edit.
- **Types have one owner.** The first stream listed with a type changes it.
  Others use a local workaround and describe the change they need in
  their commit message. Adding a field is cheap now, so ask early.
- **Mark your commits.** End each commit message with a line `Stream: N`. Push to `main`
  if your session was told to, otherwise to its own branch or `lean/stream-N`, which
  stream 13 merges. Your work must pass `scripts/check-lean-formats.py --format F`
  on a recent `main`. [If `proofs` moves](#working-on-a-stream), rerun it only if its inputs changed.
- **Use the check's linkers.** It gives each test `LLD_DIR` and `BALD_DIR`,
  with both linkers under the same names. Its opening comment explains how. The `formats`
  job in `.github/workflows/lean-proofs.yml` lists the packages and Rust targets that CI has.
  If a test needs another, say so in the commit message.
- **Report Bald's bugs.** Test the checkers on files from Bald as well
  as LLD, starting before there is a Lean linker. Reduce a wrong Bald output to a
  test and fix Bald in a separate commit.

### Stream 12: Shared core

Own `CoreLink*`. Move general code out of the ELF system linker into the
core, with ELF as its first user.

**Finished.** [The core](lean-link-core.md) has names, file access, archives, SHA-256, the
table of global names, two ways to load archive members, live code, layout, patching and
response files. The ELF system linker uses all of it, and so does
[a small PE link](link-pe.md#choosing-definitions-and-live-sections) that is
compared with LLD and run. PE, WebAssembly and Mach-O load archive members
[in the order in which names ask for them](lean-link-core.md#in-the-order-of-demand), as
LLD does. Reopen this stream when stream 13 finds the same code in two formats.

### Stream 13: Integration

Own the merges, `scripts/check-lean-formats.py` and the `formats` jobs in
`.github/workflows/lean-proofs.yml`. Write no linker features.

- Run the full check on what streams push to `proofs`. For commits on branches, fetch all
  of them, then `git log --remotes --not origin/main origin/proofs --grep='^Stream: '`. Merge each
  after the full check passes on the result. Return a broken one to its
  stream with the error, and fix only small conflicts.
- Run the check with CI's version of Node and all of its packages, since some tests do less without them.
- Add the packages that tests ask for to the CI job. It has Clang, the pinned LLD,
  MinGW, Wine, WASI libraries, Node and Rust targets. `macho-programs.yml` runs Mach-O programs on a Mac.
- Merge on local results. Keep at most one `lean-proofs.yml` run going on `main`, shared with
  stream 107, and don't hold up merges for it.
- Look for the same code in two formats and send it to stream 12.
- Settle type changes that affect several streams.

**Done when** the other format streams are finished. They are, so stream 107 now follows
the `formats` jobs and merges any later work on these formats.

### PE/COFF: streams 14 to 19

| Stream | Owns | Work | Done when |
| --- | --- | --- | --- |
| 14 Reader | `PeLinkInput`, `PeLinkRead*` | [Objects and import libraries](link-pe.md) | Finished |
| 15 Image checker | `PeLinkView`, `PeLinkImage*` | [Headers and tables of finished files](link-pe-image.md) | Finished |
| 16 Runtime checker | `PeLinkRuntime*` | [Unwind records, TLS, load configuration and resources](pe-runtime.md) | Finished |
| 17 Relocations | `PeLinkReloc*` | [The meaning of every type](pe-relocations.md) on x64, ARM64 and i386 | Finished. Every type Bald accepts is covered or listed with a reason, and agrees with LLD on examples |
| 18 Tables | `PeLinkTables*` | [Writers and readers](link-pe.md#writing-tables) of import, delayed import, export, base relocation and exception tables, and import thunks. Other streams can use the readers | Finished |
| 19 Programs | `pe_link_programs*` | [The corpus](pe-link-programs.md): programs linked from the commands of `clang`, MinGW `gcc` and `rustc`, then run under Wine. Streams 32 and 35 to 39 add to it | Finished. CI compares LLD, GNU ld and Bald |

### WebAssembly: streams 20 to 25

| Stream | Owns | Work | Done when |
| --- | --- | --- | --- |
| 20 Reader | `WasmLinkModule`, `WasmLinkInput`, `WasmLinkRead*` | **Finished.** [Reads](link-wasm.md#reading-files) object files, shared modules and finished modules | All of wasi-libc and Rust's wasm32 libraries read as `llvm-readobj` reads them |
| 21 Validity | `WasmLinkValid*` | **Finished.** [A checker](link-wasm.md#checking-validity) proved to accept exactly the valid modules, for all but garbage collection | A proved check agrees with Node on LLD and Bald modules and on damaged ones |
| 22 Meaning | `WasmLinkMeaning*` | [What a link preserves](wasm-link-meaning.md), with a proved checker that takes the arguments of `wasm-ld` | **Finished.** It accepts LLD and Bald links given their inputs, and rejects a call of the right type to the wrong function |
| 23 Relocations | `WasmLinkReloc*` | [Formula, range and encoding](link-wasm-reloc.md) of all 28 R_WASM types | Finished |
| 24 Tables | `WasmLinkTables*` | **Finished.** [Writers and readers](link-wasm.md#writing-tables) of every module section, `name` and `dylink.0`, and merging of types. Its `decode` also reads modules from other linkers, so 20 to 22 can use it | Decoding each written table is proved to give back its contents |
| 25 Programs | `wasm_link_programs*` | **Finished.** [The corpus](link-wasm.md#programs) records `clang` and `rustc` commands, links with LLD and Bald, and runs in Node | A corpus from freestanding C to WASI, C++, Rust and threads, with output compared |

### Mach-O: streams 26 to 31

Links can be checked on Linux, where an emulator runs the simpler programs. The
[Mach-O programs workflow](macho-programs.md#linux-and-mac) runs them all on a Mac.

| Stream | Owns | Work | Done when |
| --- | --- | --- | --- |
| 26 Reader | `MachoLinkInput`, `MachoLinkRead*` | Finished: [what it reads](macho-link.md#reading-files) | |
| 27 Image checker | `MachoLinkView`, `MachoLinkImage*` | **Finished.** [A proved check](macho-image-check.md) of load commands, segments, chained fixups, older dyld opcodes, the export trie and the symbol table in thin files and every slice of a universal file | The FAT32 and FAT64 proof checks table separation, bounds, alignment and pairwise disjointness before reading slices. `Fat.Layout.byte_exact` gives each payload byte a unique file position |
| 28 Runtime checker | `MachoLinkRuntime*` | **Finished.** [A proved check](macho-runtime.md) of compact unwind, `__eh_frame`, thread-locals, function starts and the code signature. It takes dyld's pointers from 27 | A proved check accepts LLD and Bald images and rejects damaged ones, including every page hash |
| 29 Relocations | `MachoLinkReloc*` | [Formula and encoding](macho-link-relocations.md) of each type on arm64 and x86-64, with paired records and GOT relaxation | Finished |
| 30 Tables | `MachoLinkTables*` | **Finished.** [Writers and readers](macho-tables.md) of chained fixups, the export trie, stubs, unwind info and an ad-hoc signature. The readers also accept what LLD and Bald write, so 27 can use them | As 24 |
| 31 Programs | `macho_link_programs*` | **Finished.** [The corpus](macho-programs.md): programs linked from the commands of `clang`, `rustc` and `swiftc` | CI runs what an emulator can on Linux and everything on a Mac, and compares LLD, Bald and Apple's linker |

### Streams 32 to 34: basic linkers

One session per format joined the finished parts. Each stated the meaning of a
successful link and proved that the linker's own check implies it.

**Done when** the C programs of the format's corpus link from the exact driver
command, run, and pass in CI.

**Stream 32 is finished.** [The PE linker](pe-linker.md) links the x64 C programs of the
corpus and static C++, and theorems say what its output does once loaded. Streams 35 to 39 added
the rest, and the linker now links the whole corpus. Nothing in the core assumed
ELF. Two things helped, and the other formats could copy them:

- Turn whatever the linker adds into sections and symbols of ordinary objects first,
  so that layout, relocation and the audit have one case.
- Keep each step a plain function whose result the next one takes. The theorem about the
  whole command then only unfolds them.

**Stream 33 is finished.** [The WebAssembly linker](link-wasm.md#linking) links the corpus's C
programs for wasm32, including `-r`. Streams 40, 41 and 43 are
finished too. The linker rejects nothing in the corpus any more.

**Stream 34 is finished.** [The Mach-O linker](macho-linker.md) links the corpus's C programs for
arm64, and theorems say what they do once dyld has loaded them. Dylibs, thread-locals and
the C++ programs that Linux can run already pass too, and so does Objective-C. **Stream 44** added
symbols passed on from other libraries, aliases and resolvers. No stream has the
debug map for `-g` or the merging of equal literals yet.

**Stream 45 is finished.** [The Mach-O linker](macho-linker.md#unwinding) keeps DWARF unwind records, so
the corpus's C++ and Rust programs link and run, on a Mac too. Calls over more than 128 MB
[go through thunks](macho-linker.md#calls-over-128-mb). Theorems say that the unwinder finds each function's own
program, and that such a call arrives.

**Stream 47 is finished.** [The Mach-O linker](macho-linker.md) links every C and C++ program for x86-64 that
it links for arm64.

### Streams 35 to 47: features

Give each its own modules and tests when it starts. Every one is done when
its programs in the corpus link, run and pass in CI.

| PE/COFF | WebAssembly | Mach-O |
| --- | --- | --- |
| 35 DLLs, exports and import libraries (finished) | 40 C++ and exceptions (finished) | 44 Dylibs and bundles (finished) |
| 36 Exceptions and unwinding (finished) | 41 Rust (finished) | 45 C++ and unwinding (finished) |
| 37 Thread-locals, the MinGW and MSVC runtimes, C++ and Rust (finished) | 42 Threads and shared memory (finished) | 46 Thread-locals, Objective-C and Swift (finished) |
| 38 ARM64 (finished) | 43 Shared modules and wasm64 (finished) | 47 x86-64 (finished) |
| 39 i386 (finished) | | |

**Stream 35 is finished.** [The PE linker](pe-linker.md#dlls) makes DLLs and import libraries for x64, i386
and ARM64, and exports from options, directives and definition files. It links against DLLs without an import
library, uses their data without `dllimport`, and loads them at the first call.

**Stream 36 is finished** for x64. [The PE linker](pe-linker.md#exceptions) links programs with C++
exceptions in both ABIs, `__try`, and every kind of frame, and theorems say that Windows finds the
rows and handlers that the inputs name.

**Stream 37 is finished.** Programs link with [MinGW's runtimes, Microsoft's and Rust](pe-linker.md#runtimes),
including thread-locals with initializers and destructors, and names in Rust's backtraces.

**Stream 38 is finished.** [The PE linker](pe-linker.md#arm64) links the corpus's C and static C++
programs for ARM64 in both styles, with stubs for branches that are too far, and they run
under Wine and QEMU. Theorems say where branches, address pairs and stubs lead.

**Stream 39 is finished.** [The PE linker](pe-linker.md#i386) links the corpus's i386 programs: without a C runtime in both
styles, C, thread-locals, resources, DLLs, and C++ with exceptions in a program and across a DLL.
The theorems about a finished link hold for i386 too.

**Stream 40 is finished.** [C++ programs](link-wasm.md#c-and-exceptions) link with both encodings of exceptions and
with those that go through JavaScript. Theorems say that code throws and catches by the right tag. Real projects from
wasi-sdk and Emscripten [link too](wasm-projects.md), with threads as well.

**Stream 42 is finished.** [The WebAssembly linker](link-wasm.md) takes `--shared-memory` for wasm32 and
wasm64, also in modules that a loader places. [Theorems](wasm-link-meaning.md#start-up-and-threads) say what the start function and `__wasm_init_tls` do in each
thread. The checker accepts what Bald makes of threaded programs, and finds mistakes in some of LLD's. Fuzzers use it.

**Stream 43 is finished.** [The WebAssembly linker](link-wasm.md#shared-modules) makes shared libraries and
position-independent programs, for wasm32 and wasm64. The theorem covers what a module does with the addresses that a
loader gives it.

**Stream 46 is finished.** [The Mach-O linker](macho-linker.md#objective-c) links the corpus's Objective-C and
[Swift](macho-linker.md#swift) programs for both machines, and they run on a Mac. A theorem says that each selector stub
sends its message. Thread-locals needed no code of their own. LLD's merging of categories and its relative method lists
only make files smaller, so they are left out.

### Streams 48 to 56: prove Bald's Rust

The reference linkers were compared with Bald on test programs. These streams
prove that Bald's own code meets the same specifications. [Aeneas](aeneas.md)
translates the shipped crate to Lean, and a theorem relates the result
to the reference's definition. They cover parts with a finished
specification, so they can run before the reference linkers are complete.
Whole links come later, following streams 10 and 11.

Rules for these streams, besides [the ones above](#rules-for-these-streams):

- **Prove the shipped code.** Do not copy it, wrap it or write a model
  of it. Moving a pure function to a smaller crate is fine if
  behavior and speed stay the same.
- **Use the reference's definition.** Import it from `verification/`. If it
  does not fit, change it there or prove that the two agree. A theorem about a new
  definition written to match the Rust shows nothing.
- **Start with one small function** and take it through translation, theorem
  and [mutation check](aeneas.md#small-crates-from-one-catalog) before planning the rest.
- **Fix what does not translate** in our Aeneas fork, not in Bald. The rules are
  [the same as for ELF links](#streams-75-to-95-prove-an-elf-link).
- **Fix the bugs you find** in a separate commit with a Rust test.
- **Prove what a function does, not how it was compiled.** An edit that keeps the behavior should need no change in Lean, or a
  small one. Add no proof that depends on the numbers of compiled blocks and locals, or on a digest of the compiled code
  ([why](#stream-130-proofs-that-survive-edits)). Where the order of calls is the subject, find them by name, as
  [the check of the driver](aeneas.md#the-elf-driver) does. Before a theorem about a function of Bald, write
  `set_option linter.unusedSectionVars false in`, not `omit [Calls σ] in`: `omit` fails once the function calls anything that needs `Calls`.

| Stream | Goal | Start with | Reference |
| --- | --- | --- | --- |
| 48 | Shared setup and lemmas (finished, see below) | | `CoreLink*` |
| 49 | PE relocations ([finished](pe-relocations.md#balds-own-code)) | | `PeLinkReloc*` |
| 50 | PE imports, exports and base relocations ([finished](aeneas.md#crates-against-the-reference-linkers)) | | `PeLinkTables*`, `PeLinkReloc*` |
| 51 | Mach-O relocations ([finished](macho-link-relocations.md#balds-own-code)) | `bald-macho-reloc-field`, `bald-macho-reloc`, `bald-macho-reloc-target` | `MachoLinkReloc*` |
| 52 | **Finished.** Mach-O chained fixups and export trie | `bald-macho-chain-encoding`, `bald-macho-export-trie` | `MachoLinkTablesChain*`, `MachoLinkTablesTrie`, `MachoLinkImage*` |
| 53 | **Finished.** Mach-O unwind info | `bald-macho-unwind-write`, `bald-macho-unwind-table` | `MachoLinkTablesUnwind`, `MachoLinkRuntime*` |
| 54 | **Finished.** Mach-O stubs, thunks and signing | `bald-macho-stubs`, `bald-macho-thunks`, `bald-macho-sign` | `MachoLinkTablesStubs`, `MachoLinkTablesSign`, `CoreLinkSha` |
| 55 | **Finished.** Wasm relocations and number encoding | `bald-wasm-input-relocs`, `bald-wasm-code-relocs` | `WasmLinkReloc*`, `CoreLink*` |
| 56 | **Finished.** Wasm types, imports and index spaces | `bald-wasm-types`, `bald-wasm-imports` | `WasmLinkTables*`, `WasmLinkMeaning*` |

A stream is finished when every function of its part that writes output bytes
has a theorem, or a recorded reason why it cannot have one yet.

**Stream 52** is finished. [Its theorems](aeneas.md#crates-against-the-reference-linkers) cover the
chained fixups, the opcode streams of older releases and the export trie, as a full link and a
patch write them. The same section lists the functions without a theorem, and why.

**Stream 53** is finished. [Its theorems](aeneas.md#mach-o-unwind-tables-and-frames) cover the encoded table, the
compaction and encodings of its entries, and the padding of `__eh_frame`. The same section lists
the functions without a theorem, and why.

**Stream 51** is finished. [Mach-O relocations](macho-link-relocations.md#balds-own-code) lists its
theorems, what they assume and the functions without one.

**Stream 49** is finished. [PE relocations](pe-relocations.md#balds-own-code) lists its theorems and
the functions without one.

The shared setup is done. [aeneas.md](aeneas.md#crates-against-the-reference-linkers)
lists each format's catalog, how to import the reference's definitions, and the
lemmas on byte arrays, little-endian fields and LEB128 numbers. `scripts/setup-aeneas.sh`
[builds the fork](aeneas.md#building-the-tools-in-a-cloud-session) in a cloud session.
On the [saved bald image](aeneas.md#saved-bald-cloud-image), use `scripts/setup-aeneas.sh --cloud`.
It builds the pinned tools for streams 80 and 121 without an Actions artifact or a hosted Mathlib cache.

**Stream 56** is finished. [Its theorems](aeneas.md#crates-against-the-reference-linkers) cover value,
table and memory types, the merged type table, and the contents of every section that
numbers types, imports, functions, tables, memories, tags, globals or exports, with element
segments and `dylink.0`. Not covered, with the reasons there: recursion groups, structs and
arrays, which the reference lacks; the reader of type sections, whose closures Aeneas
rejects; and the choice of rows in the `emit` functions, which the tools do not translate.

**Stream 48** is finished. Reopen it for another lemma that two formats need, or for
a change to the fork. Check recent commits and the proof catalogs before proving a crate.

### Streams 57 to 65: hunt for bugs in Bald

The [PE](link-pe-image.md), [Wasm](link-wasm.md) and Mach-O checkers read
finished files from any linker. Run them on far more of Bald's
output than the tests do. No Lean linker is needed.

| | PE/COFF | WebAssembly | Mach-O |
| --- | --- | --- | --- |
| Long histories of incremental edits | [57, finished](pe-relink-histories.md) | [60, finished](wasm-relink-histories.md) | [63, finished](macho-relink-histories.md) |
| Large real programs | [58, finished](pe-real-programs.md) | 61, finished | [64, finished](macho-apps.md) |
| Unusual options and generated inputs | [59, finished](pe-link-options.md) | [62, finished](wasm-option-fuzzing.md) | [65, finished](macho-fuzzing.md) |

- **Histories.** Add the checkers to the [relink fuzzers](../scripts/README.md#relink-fuzzing).
  Some patches move code, so the fuzzers compare those by behavior or symbols
  instead of bytes. Check these first. Use several hundred edits per seed,
  since most earlier bugs needed over a hundred.
- **Programs.** Link C, C++ and Rust projects with Bald and LLD, check both
  files and run them where possible. Fix a checker that is too slow or too strict
  for real files.
- **Options.** Combine options, input order, archives, COMDATs, weak symbols and section
  sizes near a limit. Extend the generators in
  `crates/bald-test-support-fuzz` before writing new ones.

If the checker refuses a file, find out whether Bald or the checker is wrong.
LLD's file for the same inputs usually tells. For each Bald bug, commit a
small Rust test with the fix. Keep a short list of what was run, for how
long, and what it found in `clanker-docs/`. Leave logs and large
inputs out of Git. Add a short run with a fixed seed to CI if it finds bugs quickly.

A stream is finished when its corpus or generator covers the format's main
features and a long run finds nothing new.

**Stream 61 is finished.** [25 real projects](wasm-projects.md) for WASI, Emscripten and no
system found one bug in Bald, C++ names left mangled in the `name` section. The checkers were too slow and
too strict for some programs, which is fixed.

### Streams 66 to 74: replace the Rust validators

**Stream 67 is finished.** `LinkReferenceMain --audit` checks [freestanding AArch64 and RV64
programs](link-arch.md#programs-from-other-linkers), and `bald-validate-aarch64` and `-riscv64` are gone.
[Stream 9](#stream-9-32-bit-and-big-endian-targets) replaced `bald-validate-elf32`, which covered i386 and ARM.

`bald-validate` and its companion crates checked finished links in Rust. Lean checkers have replaced
them, and [a short record](translation-validation.md) says what the Rust side found and what is no longer checked.

All are finished.

| Stream | Goal | Owns | Deletes |
| --- | --- | --- | --- |
| [66](#stream-66-webassembly) | WebAssembly | `verification/wasm_link_meaning.py`, `WasmLinkMeaning*` | Finished |
| [68](#stream-68-real-dynamic-programs) | Real dynamic x86-64 programs | `SystemLinkCompare.lean`, `LinkReferenceCompare.lean` | Finished |
| [69](#stream-69-static-programs) | Static x86-64 programs | `SystemLinkCompareStatic*` | Finished |
| [70](#stream-70-relinked-images) | Images that Bald has patched | `SystemLinkCompareMoved*` | Finished |
| [71](#stream-71-replay-captured-links) | Replay captured links | `LinkReferenceCapture*` | Finished |
| [72](#stream-72-pe-files-against-their-inputs) | PE files against their inputs | `PeLinkMeaning*` | Finished |
| [73](#stream-73-build-ids-and-debug-information) | Build IDs and debug information | `SystemLinkCompareDebug*` | Finished |
| [109](#stream-109-retire-the-pe-validator) | Retire the PE validator | `bald-validate-pdb` | Finished |
| [74](#stream-74-retire-the-x86-64-validator) | Switch the large tests over | The `verify-validator-*` scripts and `validator-*` workflows | Finished |

Rules for these streams, besides [the ones above](#rules-for-these-streams). ELF
streams may import ELF modules.

- **Never lose a rejection.** Before deleting a crate, list every damaged or stale file
  that its tests reject. Each needs a Lean test that rejects it, or a line in the commit
  message saying why the change does no harm. An exact layout that only Bald promises, such as
  the size of its spare space, belongs in a test of Bald, not in the checker.
- **Reject for the right reason.** A file that the checker cannot handle is not a
  detected fault. Keep "unsupported" apart from "wrong" in messages and tests.
- **Stay independent of Bald.** Read only the command, the inputs and the finished file.
  Placement records from Bald may only be hints that the checker verifies.
- **Keep other evidence.** These checkers share definitions with the Lean linker, so
  one wrong rule can mislead both. Keep running the programs and checking files from GNU ld and LLD.
- **Run the ELF checks.** Besides `scripts/check-before-commit.sh`, run `scripts/check-relr-proof.sh --static`,
  `--dynamic` or `--machines`, whichever covers your change. Streams 66 and 72 run `scripts/check-lean-formats.py`.
- **Share `SystemLinkCompare.lean` carefully.** Several streams build on it. They put
  their work in their own modules and make only small, separate changes there. Fetch `main` before each one.
- **Delete completely.** Remove the crate with its lines in `Cargo.lock`, workflows, scripts,
  Aeneas catalogs and documents. `git grep` its name with `-` and `_`.

The failures below were seen on 2026-12-23 at `9861d2a9`, on Ubuntu 24.04 with GCC 13.

#### Stream 66: WebAssembly

**Finished.** [`wasm_link_meaning.py`](wasm-link-meaning.md) links the programs that `bald-validate-wasm` tested and
rejects the same damage, except where no program or host can tell. CI's `formats` job runs it. A Bald test
checks the exact room for edits and that no unused function is kept.

#### Stream 68: Real dynamic programs

**Finished.** [`LinkReferenceCompare`](system-link.md#comparing-other-linkers) accepts Ninja, ripgrep, a development
build of Bald, and what the contract promises for executables and shared libraries, from Bald, GNU ld and LLD. Each kind of damage fails.
CI runs the contract and small release programs. The larger programs were compared by hand.

#### Stream 69: Static programs

**Finished.** `LinkReferenceCompare` accepts [static files](system-link.md#static-files) of GNU ld, LLD and Bald, with
glibc and musl, C++, exceptions, thread-local storage, IFUNCs and [placement scripts](system-link.md#names-of-a-placement-script),
and [captures](link-capture.md) of them replay. CI's `dynamic` job rejects the damaged files of `musl.rs`, `glibc.rs`,
`static_cpp.rs`, `exceptions.rs` and `scripts.rs`.

#### Stream 70: Relinked images

An incremental link may move a function, leave a jump at its old address and keep retired bytes.

**Finished.** `LinkReferenceCompare` accepts [moved functions](system-link.md#moved-functions) in static and dynamic
files from their current inputs alone. [Long random histories](system-link.md#random-histories) of every x86-64 shape
of the relink fuzzer pass, and files from before an edit that changed the output fail. The long runs are done by hand.

#### Stream 71: Replay captured links

`bald-validate-capture` records a link: the command, every file it looked for, including missing ones, and the output.
It runs the real linker, so it stays in Rust. Only the replay moves.

**Finished.** [`LinkReferenceCaptureMain`](link-capture.md) replays a capture
and prints a JSON summary. It checks every digest, then compares the output with
our plan of the recorded command. It opens nothing outside the captures, and a lookup that was not recorded is an error.

The recorder keeps `bald-validate-invocation`, which
[knows the lookups](link-capture.md#the-recorder).

#### Stream 72: PE files against their inputs

**Finished.** [A proved checker](pe-link-meaning.md) compares programs and DLLs for all three machines with the inputs of
their link. The corpus passes from LLD, GNU ld, Bald and the Lean linker, and a call to the wrong function fails. The
[relink fuzzer](pe-relink-histories.md) can run it after every edit, which found bugs in Bald. Only the check of the PDB is
still Rust, in [`bald-validate-pdb`](../crates/bald-validate-pdb/README.md), and uses the addresses that Lean found.

#### Stream 73: Build IDs and debug information

Nothing here affects a running program, so a failure must say which part of the file is wrong.

**Finished.** [`SystemLinkCompareDebugMain`](link-debug-check.md) checks build IDs, notes, debug information, symbols,
separate debug files, maps and the records of `--emit-relocs` of programs from Bald, GNU ld and LLD, and the objects from `-r`.
For [stripped final links](link-debug-check.md#stripping-while-keeping-records) from GNU ld and Bald in GNU mode,
the checker needs independent evidence of placement before comparing retained records. LLD and Bald in LLD mode refuse the option pair.
Each damaged file in the tests of `bald-validate-build-id` and `-debug` fails in Lean.

Both comparisons also accept [links with link-time optimization](link-debug-check.md#link-time-optimization), given the
compiler's native objects. The check of LLVM's resolution choices stays in `bald-validate-lto`.

#### Stream 109: Retire the PE validator

**Finished.** Split from stream 72, whose [checker](pe-link-meaning.md) replaced the Rust one. It and
[`bald-validate-pdb`](../crates/bald-validate-pdb/README.md), which has the PDB checks, were run on every file that the
deleted scripts rejected. They reject the same ones, except for changes that do no harm, such as a damaged index of
an import library. `pe_link_meaning.py` and `pe_link_pdb.py` keep the damaged files, and CI's `formats` job runs both.

#### Stream 74: Retire the x86-64 validator

**Finished.** The scripts, fuzzers and workflows use the Lean checkers, and the x86-64 crates are gone with their
Aeneas proofs. Only [the recorder with its list of lookups](link-capture.md#the-recorder), and the LTO and PDB
checks remain in Rust. [The record](translation-validation.md) compares time and memory and lists what is no longer rejected.
The comparison now checks standalone x86-64 DTPOFF fields against one TLS base per section.
Without an explicit access it does not trace arbitrary register setup. It also checks loader SIZE32 writes
and accepts mapped, inert REL tables. Active REL remains unsupported, and the whole-link and short
specifications still exclude DT_REL tags.
For [library scripts](link-reference.md), both the comparison and meaning checkers evaluate constant
`ASSERT` expressions, including in `INCLUDE` files. Symbols and location queries still need an environment.
The largest Mold workloads need more memory than a hosted runner has, and have not been run in Lean.

## Streams 75 to 95: prove an ELF link

These split [stream 10](#stream-10-rust-equivalence) and
[stream 11](#stream-11-incremental-equivalence), for static x86-64 output with
the default layout. The [rules for proving Bald's Rust](#streams-48-to-56-prove-balds-rust)
apply, with `CoreLink*` and `LinkReference*` as the reference.

**Order.** Start 79 to 95 now.

- **Prove the stage statement.** [They are listed here](link-reference.md#the-stages-of-bald). If one
  is wrong or cannot be proved, change it and repair the [join](../verification/aeneas/BaldJoin.lean)
  in the same commit instead of proving something nearby.
- **Try the entry point first**, and the largest functions below it:
  `scripts/check-crates-aeneas.py --try ~/aeneas gc-mark crate::gc_drain`
  lists what Aeneas rejects. `--include` adds bodies from other crates, and `--labels` saves
  memory where conditions are nested.
- **Fix our Aeneas fork first.** If Aeneas rejects Bald's code, reduce the error to a small
  program and send it to stream 157, which fixes it in the [fork](aeneas.md) with that program as a test. Go on with
  something else meanwhile. Don't rewrite Bald to suit Aeneas, even if the rewrite costs nothing. Change the Rust only if
  you would make the same change without a proof, or if stream 157 says that the fork can't reasonably learn the
  construct. Then say so in the commit message. Moving a function unchanged to a smaller crate is still fine.
- **Never slow Bald down for a proof.** Compare the instruction counts of large links before and after
  each change to a hot path. If a change costs any, don't push it. Until the fork can translate
  the faster code, state an assumption and list it in stream 10.
- **Use the `elf` catalog** for fresh links and `relink` for incremental ones.

### What Aeneas rejects

On 2026-12-23 we tried 22 functions, mostly the entry points of each stage, and most failed. The
fork now translates most of what they use, including closures that hold borrows. See
[what translates and what to rewrite](aeneas.md#rust-that-aeneas-rejects).

### Shared parts

| Stream | Goal | Work | Done when |
| --- | --- | --- | --- |
| 75 Closures in Aeneas | Translate closures that keep or receive borrows | **Finished.** [What works and four limits](aeneas.md#rust-that-aeneas-rejects). If you change the fork, push to `lean-fixes`, [check Bald](aeneas.md#rust-that-aeneas-rejects) and move the pin | `drain_pre::go` apart from its recursion, `group` and `record_and_dedup` have no error about closures that hold borrows |
| 75 (second part) The Aeneas fork | Translate what other streams report, in two sessions. One: writes through `&mut [&mut [T]]`, closures that capture `&mut` (83) and small gaps. Two: `ParIteratorExt`, joins of values with nested shared borrows, `Vec::push` of `&mut` slices, and what 84, 86, 93, 94 and 121 to 125 report | [What works and what doesn't](aeneas.md#rust-that-aeneas-rejects). Push fixes to `lean-fixes` with a test each, then [check Bald](aeneas.md#rust-that-aeneas-rejects) and move the pin | The functions that these streams reported translate, or their documents say how to do without |
| 157 The Aeneas fork, for all formats | Translate Bald's Rust as it is, so that proofs need no rewrites | Take what the PE, WebAssembly and Mach-O streams report, most frequent cause first. Then go through [the rewrites](aeneas.md#rust-that-aeneas-rejects) that Bald has needed so far, and make the fork accept the original shapes. Push to `lean-fixes` with a test each. Stream 133 checks Bald and moves the pin | Each reported construct translates, or the document says why it can't. The table of rewrites has no row that the fork could reasonably handle |
| 76 Other gaps in Aeneas | The other causes, and memory use | **Finished.** [What the fork fixes and what to rewrite](aeneas.md#rust-that-aeneas-rejects). The pin includes the fixes | Every row is fixed or has a recommended rewrite |
| 77 Parallel code | Parallel work gives the sequential result | **Finished.** [A model of `bald-par`](aeneas.md#parallel-code) and [what it assumes](#stream-10-rust-equivalence). Add an operation to the model when a proof first needs it | A translated caller of each operation has a proof, and stream 10 lists the assumptions |
| 78 Stage statements | One Lean statement for each stage below | **Finished.** [The claims and the join](link-reference.md#the-stages-of-bald) | Streams 79 to 90 each have a statement, and the join is proved from them |

### Stages of a fresh link

| Stream | Stage | Start with |
| --- | --- | --- |
| 79 | Read objects: sections, symbols, relocations and names | `ReadsTables` [is proved](link-reference.md#the-stages-of-bald) for `object_file`: sections, symbols and names. The relocations, the hashes of global names and the section groups are proved too. So are the rows that an archive scan supplies. [What is left](link-reference.md#reading-objects): a relink cache [supplies the right rows](../verification/aeneas/CacheJoin.lean) if its code keeps `CacheAnswers` and files keep `OneFile`; and `complete`: the parser [accepts every object](../verification/aeneas/ObjectParses.lean) that is not `Malformed`, but some functions behind it are not translated, such as the zlib decoder, and what they do [is assumed](link-reference.md#reading-objects) |
| 80 | Archives: indexes, and which members to load | `bald-input-archive-index`, `bald-resolve-extract-worklist`, then `bald-resolve-extract-drain`. [Loading order](link-resolve.md#proof-structure), `ScanOrder::key`, `LazyTable::pick`, `keeps_seed`, `QueueEntry::settled`, `QueueEntry::reference_from`, `QueueEntry::from_member`, `QueueEntry::wanted`, `Definition::promotion` and the load ranks (`ranks`) are proved. [DrainRun](../verification/aeneas/DrainRun.lean) proves that a drain built from these decisions loads the reference's members, with several archives and groups, [if Bald reports no contested name](link-resolve.md#proof-structure). It leaves out COMMON symbols and archives with a name in two members. Its steps are written by hand, and proofs connect them to `serial_step`, `append_rows` and the claims of `Chosen`. The drain translates as it ships, except LLD's ordered form (`lld_order::settle`). [LoadedMembers](../verification/aeneas/LoadedMembers.lean) proves that a run of `drain_with_threshold` is a run of `DrainRun`, and so that the members it marks are those that the reference loads, under the assumptions about the archive drain above. **`ExtractClaim` is open** for these reasons and for those below. `SameFiles.identity`, on which `HeaderClaim` depends, concerns only the reference's note for a build ID: [Asks.note](../verification/LinkReferenceNoted.lean) proves it for the last file of the request, which `Match.note` has to name. The table of archive names that `build_table` makes has a proof, [except for its outermost steps](#stream-10-rust-equivalence). The drain writes the table through atomics, which the translation does not show, so `DrainRun` assumes the table's contents after each load (`At`). [SeedRun](../verification/aeneas/SeedRun.lean) adds the seeds that start the queue, if the list of the named files' references is complete. [command_links](../verification/LinkReferenceStages.lean) says that these are the files which the reference selects for the command. If a name is contested, Bald takes the references again in GNU ld's scan order, and [Replay.exact](../verification/LinkResolveReplay.lean) proves that this loads the same members in the same order, for steps also written by hand. It includes COMMON symbols and archives with a name in two members. `DrainRun` leaves both out, and they are next there, then its assumptions, and `needed` in `bald-resolve-load-order`. [ScanStart](../verification/aeneas/ScanStart.lean) proves that `settle_in_scan_order` takes those steps where no COMMON symbol waits. The index reader and the symbol walk, which loops over borrows stopped, are to be tried again with the pin 6cd9c977 |
| 81 | Names: the winning definition, COMMON and COMDAT groups | Proved in GNU and LLD mode: [every name that an object uses ends up with the definition of the reference](aeneas.md#small-crates-from-one-catalog), from [the walk over the objects](link-resolve.md#connection-to-bald-and-limits) to the finished table, with `--defsym` and the default bounds, and [both linkers drop the same COMDAT groups](link-comdat.md#from-rust-to-lean). What this assumes is listed under "Assumptions about binding names". `BindClaim` is open. [`Bound.names` follows for the symbols of objects](aeneas.md#small-crates-from-one-catalog) (`Whole.names`), and all of `Bound` for every set of options that the reference can end up with (`Whole.offers`). That covers the definition that Bald takes if the program cannot contain the reference's winner (`Passes`), if Bald leaves out exactly the definitions that it cannot contain (`Leaves`). `Bound.groups` also covers followers of lost sections (`groups_dropped`). Missing: that Bald's walk leaves out exactly these (`Leaves`), that Bald's search finds each section X for which the reference places `__start_X` or `__stop_X` (with that, [`BindClaim.owns` is proved in GNU mode](aeneas.md#small-crates-from-one-catalog), `Whole.owns`), and `refuses` and `complete` of `BindClaim`. For `refuses`, the check of definitions in dropped followers (`orphans::check` in bald-resolve-run) needs a proof: it refuses two strong definitions if one is in a section that Bald dropped with the section that it follows (SHF_LINK_ORDER). `.gnu.linkonce` sections. Then make the reference follow GNU ld and LLD for inputs that define `_end`, `_edata` or `__bss_start`, and remove `Unassigned` from `Asks` ([why](link-reference.md#the-stages-of-bald)) |
| 82 | Live sections. [What is proved and what is missing](link-reference.md#live-sections) | [GcDrives.sound](../verification/aeneas/GcDriven.lean) proves it for the links that `Aside` doesn't leave out, if the driver does what `GcDriven` lists. Left: prove `GcDriven` for the shipped driver, and the links in `Aside` |
| 83 | Output sections and the order of inputs in them | Proved ([list](aeneas.md#small-crates-from-one-catalog)): the name of an input's output section (`output_name`), one input at the end of its section, how a file's sections find their runs and fill them (`ChunkLookup::place`), the class table, GNU mode's sort of constructors, the offsets after any sort, COMMON symbols in one block, which output section an input joins and the order in which the inputs bring them (`OutputLookup`), and the final order of the sections (`SectionOrder`). For all inputs together, the serial binning of both modes gives each section exactly its inputs, in order and without overlap (`StoreLink`), and parallel binning gives the same result (`RunMembers`, `FileRuns`). Moving the notes of GNU mode loses no section and keeps the final order usable (`NotePlaces`). [arranged_of_binned](../verification/aeneas/ArrangeStage.lean) derives all of `Arranged` from sections whose slots don't overlap (`Binned`), whatever stage 84 does with the merged ones. [binned_of_rows](../verification/aeneas/ArrangeRows.lean) gets the places and permissions from the packed list of each section's inputs (`Rows`). [BinRows](../verification/aeneas/BinRows.lean) proves for GNU mode that two inputs share a section of the binners exactly if GNU ld puts them together, and that the type and permissions of a section are those that `Rows` asks for. [rows_of_delivered](../verification/aeneas/BinDelivers.lean) derives `Rows` from the binners' sections and from what later steps keep (`Delivered`): they may renumber sections, sort inputs and append COMMON symbols and merged entries. [ArrangeClaims](../verification/aeneas/ArrangeClaims.lean) proves `ArrangeClaim.whole` for GNU mode from [what is still assumed](#stream-10-rust-equivalence). [follows_row](../verification/aeneas/RowFollows.lean) gives stage 85 `NamedBounds.Follows` for a section that its inputs fill. [numbered](../verification/aeneas/ArrangeClaims.lean) gives it `Numbered`. Next show that these inputs are the ones that `Named.Spans` counts. Then remove [assumptions](#stream-10-rust-equivalence), first that `sort_init_priority` and `gnu_text::sort` pass their lists on, which needs the next Aeneas pin, and that `priority_inputs` has every constructor. |
| 84 | Merged strings and constants | `bald-merge-starts`, `bald-layout-bin-merge-core`, then `bald-layout-bin-merge-dedup` |
| 85 | Addresses, segments and symbol values | [Proved](aeneas.md): the LOADs and addresses of a default layout (`bald-layout-segments`, `bald-layout-builtin-step::plain`), also in the terms of `Addressed` (`LoadStage`); the values of symbols in copied and merged sections (`bald-layout-assign-symbols`), and of each kind of global (`bald-layout-assign-values`); the thread-local block (`TlsStage`). Left: the [open parts](#open-parts-of-stream-85) |
| 86 | Relocation scan: GOT, PLT and TLS slots | `bald-reloc-scan-x86-64-classes`, then `bald-reloc-scan-x86-64` |
| 87 | Relocated section contents | **Finished.** [The theorem](link-reference.md#relocated-contents) and [what it assumes](#stream-10-rust-equivalence). Its part of `Faithful.apart` is in the assumption about the writer, since `run_fresh` and `JobWriter::run` write through raw pointers |
| 88 | Unwind records and `.eh_frame_hdr` | **Finished**, but [without an example](#stream-127-unwinding-and-startup) for the claim. `UnwindClaim` is proved from `Supplied` ([theorem](aeneas.md#small-crates-from-one-catalog)), and `sizes`, `Records`, `Stored` and `Writer` from what the stages read and how they call each other (`FrameJoined`, `FrameHeadless`, `FrameOrdinary`, `FrameBare`). [What it assumes](#stream-10-rust-equivalence) is mainly what layout passes on (`Passed`) and what both stages read from the inputs (`Read`, `Serves`) |
| 89 | Headers, symbol tables and the written file | **Finished.** [The theorem](aeneas.md#headers-of-an-ordinary-elf-file) and [what it assumes](#stream-10-rust-equivalence). Its part of `Faithful.apart` is `HeaderStage.leaves`: these writers change only `headerZone` and the end of the file |
| 90 | From arguments to the inputs and options of a link | `bald-args-parser`, `bald-args-build-elf`, then `bald-elf-driver-inputs` |

[plain_complete](../verification/aeneas/ParsePlain.lean) proves keyless GNU object success or `Unfit` on a 64-bit host
for the plain section domain without `QuietContents`. The [controls](../verification/aeneas/ParsePlainCases.lean)
cover both compression markers, stabs, truncation and bad names. Discharge the relocation reader's `Quiet.stream`
and `Blames` assumptions and connect the foreign contracts and parser wrapper to the caller.

[CacheAnswers](../verification/aeneas/CacheAnswers.lean) traces unchanged hits for the actual usable key through
earlier records to the three returned tables. [object_step](../verification/aeneas/CacheAnswersObject.lean) supplies
the history step. The general `CacheJoin` claim still needs the caller's key, dispatch, index provenance and `OneFile`.
Prove persistence and handle patched records.

Some streams have a second statement, about how the [driver](aeneas.md#the-elf-driver) mixes the stages: `Faithful.overlap` for
82, and `Faithful.apart` for 87 to 89 together.
[DriverMarks.overlap](../verification/DriverMarks.lean) proves the equality, including failures, from staged marking facts.
Next supply its `View` and prove `Runs` for the shipped GNU static calls, including the guard, stable targets, drain closure, late roots and common sweep.

[DriverWriters.apart](../verification/DriverWriters.lean) derives the other field from the final layout and writer facts.
For ordinary fixed-address static x86-64, [staticFacts](../verification/aeneas/DriverWritersStatic.lean) joins the stage
conditions. The proof covers overwritten stores and gives serial equivalence for mixed schedules.
Still needed are the correspondence between sections and rooms, fixed store traces from the actual calls,
job bounds including the unloaded tail split, and an empty dynamic job. This leaves the thread model open.

For stream 89, [driver_finish](../verification/DriverFinish.lean) proves `Completes.finish` for a disabled request or a
dedicated build-ID note under `FinishInputs`. The [witness](../verification/DriverFinishWitness.lean) changes bytes
360 through 363 and rejects changes just outside that range and in the code. [DriverIdentifyCall](../verification/DriverIdentifyCall.lean)
connects disabled and verbatim requests to the model. [DriverNotePrepared.fromNote](../verification/DriverNotePrepared.lean)
derives readiness from a readable directory and a unique allocated note. Supply the directory, layout and filtered
settings from Rust. Digest selection, random generation and cache effects remain open.

For stream 120, [two static GNU links](../verification/DriverPositiveExample.lean) satisfy the acceptance premises together.
The [controls](../verification/DriverPositiveExampleControls.lean) distinguish the original pair without a relocation from
one live PC32 reference to the second file. The latter changes the byte at offset 4099 from zero to one. Prove membership
in the production domain and the Rust driver hypotheses to use this result for Bald.

[DriverResponseOrder](../verification/DriverResponseOrder.lean) preserves repetitions and order in one GNU response
file of quoted paths without nested references or NUL. [DriverNoGrowth](../verification/DriverNoGrowth.lean) preserves
file and section numbers for nonempty selected inputs with collection off. Transport to `Chose` also excludes frame candidates.

[DriverJobJoin](../verification/DriverJobJoin.lean) recovers static writer order from visible stores and job returns
under `Apart`. Production synchronization still needs evidence. [DriverGNUProperties](../verification/DriverGNUProperties.lean)
relates the mapped property word to selected inputs and forced bits given header and byte evidence.
[DriverStaticProtection](../verification/DriverStaticProtection.lean) covers a fixed executable without RELRO
or an interpreter, including writable load coverage of each IRELATIVE target.
[DriverCtorOrderTables](../verification/DriverCtorOrderTables.lean) derives constructor coverage and order
for one pointer per contribution and an empty resolver range, given placement and ordering evidence.
[DriverLegacyWalk](../verification/DriverLegacyWalk.lean) covers the four legacy section families from the
ordinary base map, distinct keys and packed intervals.

[DriverLldProfileHands](../verification/DriverLldProfileHands.lean) derives the LLD job for the direct regular
static command, including bare Bald and explicit flavor selection. [DriverEntrySymbol](../verification/DriverEntrySymbol.lean)
traces a strong regular `_start` through placement and header writes to the opened entry field. Derive the winner and layout.
[DriverLoadAlign](../verification/DriverLoadAlign.lean) proves the load step for matching serialized rows and a serving
fixed layout with no TLS or a bounded TLS template.

[DriverBssMemory](../verification/DriverBssMemory.lean) handles a non-TLS NOBITS piece in the zero tail of one load
with empty startup relocations. [DriverStaticNamed](../verification/DriverStaticNamed.lean) derives the named field
after header-preserving stores with equal startup endpoints. [DriverNoResolvers](../verification/DriverNoResolvers.lean)
characterizes resolver ownership for IFUNC-free inputs by absence of mapped startup IRELATIVE requests.
[DriverNoRoutinesStage](../verification/DriverNoRoutinesStage.lean) removes the direct startup routine obligation
when the selected atoms and opened static directory exclude both routines. The other contents obligations remain.

[DriverNamedRanges](../verification/DriverNamedRanges.lean) derives named section endpoints from packed rooms,
direct input order, grouping and the aligned cursor. [DriverInputBounds](../verification/DriverInputBounds.lean)
bounds layout counts by selected section tables, with allowances for NOBITS and extras. The driver must supply
the packing, key and map evidence.

[DriverNoInterpreter](../verification/DriverNoInterpreter.lean) derives static launch facts for a successfully opened
ET_EXEC with no PT_INTERP. The [loader proof](../verification/DriverNoInterpreterLoader.lean) keeps the empty-tag case.
[DriverNoBuildId](../verification/DriverNoBuildId.lean) relates disabled, discarded and NOBITS notes to an absent
request and unchanged bytes. [DriverNoLibraries](../verification/DriverNoLibraries.lean) proves the no-library
claim for direct regular x86-64 objects under the stated path and request restrictions.

[DriverDuplicateRegular](../verification/DriverDuplicateRegular.lean) exhibits strict reference refusal for distinct
regular definitions of `f`. Transferring refusal to the production driver still requires reader and binding soundness.

[DriverWriterReplays](../verification/DriverWriterReplays.lean) connects a joined writer log on one fresh
prefix to the bytes visible at identification. Queue acceptance, synchronization and the OS mapping are premises.
[DriverLastHint](../verification/DriverLastHint.lean) derives first-round settlement under the retry and address
contracts for the small static case. [DriverStrongHome](../verification/DriverStrongHome.lean) derives homes from
unique strong winners and row and path correspondence. [DriverLoadPages](../verification/DriverLoadPages.lean)
uses ordered LOAD correspondence, ordinary starts and a bounded placement budget for page separation.

[GcLinkOrderDriver](../verification/aeneas/GcLinkOrderDriver.lean) derives the link-order groups of stream 82
from indexed files using [GcLinkOrder](../verification/aeneas/GcLinkOrder.lean). It assumes a schedule
that carries the results of a permutation of numbered jobs. [armed_groups](../verification/aeneas/DrainedGroups.lean) now has
the same groups from the shipped iterator. The [witness](../verification/aeneas/GcLinkOrderWitness.lean)
keeps both dependents of one owner and checks omissions, reversal, numbering and wraparound.

[DriverBaseIndex](../verification/DriverBaseIndex.lean) derives exact section addresses from distinct keys and
placement rows. [DriverRepeatedPaths](../verification/DriverRepeatedPaths.lean) identifies repeated regular files
by occurrence. [DriverNoClones](../verification/DriverNoClones.lean) rules out lost rows on the frameless static
path without GC or COMDAT under the header retention and numbering premises. [DriverWeakUse](../verification/DriverWeakUse.lean)
relates absent weak absolute references to a zero target and the stored addend.

[DriverMappedHeaders](../verification/DriverMappedHeaders.lean) uses the first LOAD reservation and disjoint
file ranges to locate the program headers. [DriverBssEdges](../verification/DriverBssEdges.lean) bounds the data
and BSS symbols for fitting, ordered pieces with NOBITS last. [DriverWriterSeparation](../verification/DriverWriterSeparation.lean)
derives writer separation for a symbol and string tail outside the loaded prefix.

[DriverStartupApplied](../verification/DriverStartupApplied.lean) checks the mapped IPLT records against the
startup bounds and symbols. [DriverWrittenWords](../verification/DriverWrittenWords.lean) relates the resolver
rows to writable words. [DriverFileNoFrames](../verification/DriverFileNoFrames.lean) handles empty unwind
descriptions given the frame exclusions, header bounds and requested count check.

[DriverPCNumber](../verification/DriverPCNumber.lean) carries active RELA row numbers through direct ordinary selection.
[DriverNoSlotPC](../verification/DriverNoSlotPC.lean) permits empty slots for internal non-IFUNC PC32 uses in ET_EXEC
when instructions stay unchanged. Scan completion, displacement bounds and writing remain open.
[DriverMissingStrong](../verification/DriverMissingStrongExamples.lean) exercises shared GNU linking with `-z defs`.
The cross-file call binds while the rooted strong load of `v` lacks a provider. The [controls](../verification/DriverMissingStrongControls.lean)
cover resolution, optional binding and waived diagnostics.

[DriverGnuDomain](../verification/DriverGnuDomain.lean) restricts raw commands and snapshot bytes independently
of link success. It admits one to 64 direct GNU object names, optional stripping and bounded regular x86-64 inputs.
The [PC32 pair](../verification/DriverGnuDomainPositive.lean) meets the positive premises. A [duplicate definition](../verification/DriverGnuDomainClash.lean)
meets the domain and clash predicates on the same arguments. Establish reader validity, strict refusal in this domain
and a production instance of the system equivalence.

[DriverStaticOpenFinish](../verification/DriverStaticOpenFinish.lean) connects a ready static write to opening
and finishing the same bytes with identification disabled. Extent, ELF fields, equal startup endpoints and
the remaining stage obligations are premises. The [PC32 example](../verification/DriverStaticOpenFinishExample.lean)
uses model stores.

[BindLeaves](../verification/aeneas/BindLeaves.lean) accounts for direct definitions omitted by the winner walk
under the matching header, numbering and shard assumptions. Connect the per-shard result through `BindJoined.symbol`
to `Whole.finished`. Derive the header and summary facts and handle edits, empty sections and dropped followers.

[DriverOwesJoin](../verification/DriverOwesJoin.lean) joins five final-stage proofs on one opened file.
[The static specialization](../verification/DriverOwesJoinStatic.lean) uses empty startup and constructor ranges,
no frames and untraced input and output. [Two GNU examples](../verification/DriverOwesJoinExamples.lean) recover
`Means` with model stores and layout projections, including the PC32 patch. Prove the production correspondence,
layout and residual contents obligations and the remaining fields of `Correct`.

[DriverJoinedLoads](../verification/DriverJoinedLoads.lean) derives both page and alignment checks from one
ordered LOAD table and bounded placement for 4 KiB loads without TLS or RELRO. Other alignments require
the serving and packing premises. [DriverMemoryImage](../verification/DriverMemoryImage.lean) uses one RW
load for zero bytes and access on a single ordinary BSS atom, including RELRO rounding and an empty startup
range. Serialization and general placement remain open.

[DriverStaticTableJoin](../verification/DriverStaticTableJoin.lean) joins constructor order and populated
startup records on one fixed static image. It reads both halves of `r_info` and accounts for skipped NONE rows.
The [witness](../verification/DriverStaticTableJoinTests.lean) includes init and fini arrays, one IRELATIVE and a
writable target. The production driver must supply executable scope, header and record bytes, zero dynamic count,
a successful open and ordered placement.

[DriverGrowthChoice](../verification/DriverGrowthChoice.lean) identifies the allowed extension for numbered
candidates with GC off. Carrying kept uses into scan also needs frame exclusions and candidate agreement.
[DriverNoLibChoice](../verification/DriverNoLibChoice.lean) characterizes the library row on direct GNU reads
given report provenance. Lazy search and the other selection fields remain open.

[DriverNoIdAtFinish](../verification/DriverNoIdAtFinish.lean) derives finish requests from parsed and selected
widths. No-ID jobs admit arbitrary layout projections. An enabled ID still needs directory and note bytes,
and the parser and chosen settings must agree.

[DriverAuditWriter](../verification/DriverAuditWriter.lean) equates mixed traces with existence of a joined
log and characterizes the barrier by indexed job histories. The [five-job controls](../verification/DriverAuditWriterControls.lean)
show how early return, duplication and misattribution can preserve final bytes while violating the barrier.
Overlapping jobs can pass the barrier and disagree with serial output. Certify the observed Rust schedule,
visibility and separation before applying the replay result.

[DriverRouteFreshExecution](../verification/DriverRouteFreshExecution.lean) excludes the modeled foreign exits
for a parsed GNU job, direct load orders and materialized objects. [The PC32 trace](../verification/DriverRouteFreshCases.lean)
joins those guards to a successful unexcused reference. Its model stages return empty bytes. Establish Rust guard
correspondence, valid orders, scan facts and actual calls before using the trace for production. Image agreement
and failure coverage remain open.

[DriverRouteLast](../verification/DriverRouteLast.lean) recovers the scan and layout fields from a successful
static replay under the first-assignment policy and identifies them with those of any matching `Ready`.
[The PC32 controls](../verification/DriverRouteLastControls.lean) model addresses and use empty writers.
The Rust observations, policy, stage fidelity, threads and selection and slot soundness remain obligations.

[DriverAuditRefusal](../verification/DriverAuditRefusal.lean) relates consistent strong owners to the absence
of duplicate offers. In the [one-byte control](../verification/DriverAuditRefusalControl.lean), weakening one
definition keeps both files and lets the strong text symbol win. Both inputs satisfy the raw domain. This
checks reference selection and the refusal premise. Production binding and lazy retries remain open.
In the weak control, GNU ld 2.44 and the tested Bald 1.1.0 GNU-mode build both put `f` in `.text` at
`0x401001`. Their symbol rows differ. GNU ld reports OBJECT of size 1 and Bald reports NOTYPE of size 0.
Check the output metadata policy separately from the choice of owner.

[DriverHeaderLoads](../verification/DriverHeaderLoads.lean) joins page, alignment and header checks for one
fixed static image with ordinary 4 KiB placement and empty startup. [DriverPlacedApart](../verification/DriverPlacedApart.lean)
derives separation from covered piece occurrences, local bounds and disjoint solid rooms. The driver must
still establish placement correspondence, geometry and serialized header evidence.

[ReaderFlagsObject](../verification/aeneas/ReaderFlagsObject.lean) relates the stack note and all 32 e_flags bits on the same x86-64 input given successful GNU object and system reads, a nonzero name table index, Layouts and FlagCast at offset 48. Ordinary matching notes require consistent executable bits. [Controls](../verification/ReaderFlagsExamples.lean) cover missing, suffixed, filtered and conflicting duplicates. Compose with object_file_reads, supply layout and reader facts and address nonordinary notes and final defaults.

[DriverRetainRoots](../verification/DriverRetainRoots.lean) follows implicit non-frame roots and resolved -u targets through kept pieces to base addresses. The static join still assumes Fits, Laid, matching merge stability and six other layout checks. [Examples](../verification/DriverRetainRootsExamples.lean) remove each root and erase each required base.

[DriverDiagnosticRoom](../verification/aeneas/DriverDiagnosticRoom.lean) bounds serial GNU live diagnostic sites from decoded relocation counts and checks undefined prefix coverage against ranks. The 64-bit refusal corollary needs bounded file, global and per-file counts, faithful reads, a returning run and a live strong unresolved use under refusal policy. [Controls](../verification/aeneas/DriverDiagnosticRoomControls.lean) test stale, repeated and missing indices, truncated reads and weak uses. Upstream resolution, retries and the full driver clash implication remain open.

[DriverAuditExcused](../verification/DriverAuditExcusedControls.lean) replays the PC32 pair through nested responses, proves unique selection with no excuse and rules out an always-refusing linker. A claim covering this invocation must return an output satisfying Shows. [Narrow edits](../verification/DriverAuditExcusedNarrow.lean) distinguish cross-file PC16 from same-section PC16 on selected rows. Byte-level reparsing is executable evidence only. General parser correctness and production equivalence remain open.

[DriverCopyGaps](../verification/DriverCopyGaps.lean) derives both copy gaps around a single PC32 field from ordered stores and later disjoint writes. The section result needs replay of the actual output slice, placement, field correctness and no loader writes. [Mutations](../verification/DriverCopyGapsExamples.lean) distinguish a bad displacement from damaged adjacent bytes. Deriving the production trace, translated stores and scan remains open.

[DriverNoChangeBytes](../verification/DriverNoChangeBytes.lean) proves holds for a kept read-only non-code, non-TLS PROGBITS contribution without relocations given static opening with an empty relocation interval, mappability, alignment, a covering stored load and exact bytes or a disjoint patch witness. [Tests](../verification/DriverNoChangeBytesTests.lean) vary bytes, permissions, extents and loader writes.

[DriverNoGotAlias](../verification/DriverNoGotAlias.lean) supplies slots from relative row coverage and an empty startup range on an opened file. The other six Contents fields remain premises. [Controls](../verification/DriverNoGotAliasExamples.lean) exercise the delivered PC32 case and a GOTPCREL model with writable overlap. Production replay and general GOT separation remain open.

[DriverStartupWords](../verification/DriverStartupWords.lean) supplies startup table and resolver word checks from one opened nonempty Rela interval, matching edge symbols, full r_info 37 and writable coverage. [BSS tests](../verification/DriverStartupWordsTests.lean) vary bounds, type, index, size and permissions. Emission and resolver ownership remain open.

[DriverVisibilityFit](../verification/DriverVisibilityFit.lean) derives the visibility row for successful static GNU x86-64 object choice without command definitions given two-bit notes and per-name report agreement. It allows script hiding. [Controls](../verification/DriverVisibilityFitControls.lean) expose a protected mismatch and weak hidden and internal constraints. Rust report extraction and other Fits rows remain open.

[DriverReplayTail](../verification/DriverReplayTail.lean) recovers static table slices in visible bytes after a joined replay and relates them to driven.write for matching calls. It assumes checked layout and placement, extent, header lengths, nonempty symbol and string payloads and fresh mapping. [Controls](../verification/DriverReplayTailControls.lean) exercise interleaving, a changed string byte and truncation. Production trace provenance, serialization and identify remain open.

[DriverLayoutBundle](../verification/DriverLayoutBundle.lean) derives Layout and recovers the same header table on one opened image. It needs Fits, merge stability, Laid, name and legacy coverage, strong entry binding and stores, empty startup and matching bounded ordinary LOADs. [Reversed .ctors bases](../verification/DriverLayoutBundleControls.lean) break walked while apart still holds. Production calls must supply the evidence.

[DriverDomainOpen](../verification/DriverDomainOpen.lean) lifts individual reads on a stable snapshot to ordered GNU opening, including repeated paths and first edit failures. Exact bytes exclude wrapping, exports and loadedOnly. Gathering needs direct sources, nonlazy options and no inserted asks. Binding and archive search remain separate.

[DriverDomainNames](../verification/DriverDomainNamesSelection.lean) carries the absence of allocated frame tables through trim and permitted growth. The null row may still spell .eh_frame. The driver result assumes AsksSystemFor and retained byte correspondence with Direct inputs. Output headers remain separate.

[DriverDomainRela](../verification/DriverDomainRelaRows.lean) recovers ordered x86-64 RELA rows and widths on regular GNU inputs given a successful direct parse and a relocation-reading section. The selected corollary assumes selection. Target write bounds, resolution and placement remain open.

[DriverBssBoundary](../verification/DriverBssBoundary.lean) ties five unoverridden aliases and an empty startup interval to the protected zero tail of one opened static image. It needs adjacent stored output and aligned BSS, consistent indexing, no .rela.plt, fixed loads, writable bounds and RELRO permission. [Shifting __bss_start](../verification/DriverBssBoundaryTests.lean) breaks edges without breaking memory checks. General layout and emission correspondence remain open.

[DriverFinishTrace](../verification/DriverFinishTrace.lean) follows the reached no-ID setting through the same write to Stage.link and Shows. It needs Settings.ClaimFor, reached read and selection, Ready, write, StaticWrite and OutputOwes. [The PC32 example](../verification/DriverFinishTraceExample.lean) rejects a requested ID at identify. Production correspondence and requested-ID writing remain open.

[DriverStaticLate](../verification/DriverStaticLate.lean) joins tables, contents and unwind on one opened static ET_EXEC with no interpreter or dynamic symbols, empty startup relocations, placed ordered or empty arrays and quiet inputs. Callers supply Layout and Contents and the trace and header facts. [Controls](../verification/DriverStaticLateTests.lean) distinguish enabled lookup with zero mapped rows from a stray row.

[DriverAddressPass](../verification/aeneas/DriverAddressPass.lean) connects the ordinary route, default assignment and header writer to Passed for GNU static code and data without special headers. It assumes matching command and notes, route inputs, section and order facts, successful assignment, copies between calls and independent bounds and counts. [Controls](../verification/aeneas/DriverAddressPassControls.lean) vary route, alignment, stack, TLS, notes, interpreter and RELRO. Opened output and a full driver instance remain open.

[DriverDomainSymbolKinds](../verification/DriverDomainSymbolKindsSelection.lean) transfers binding and type bounds through both edits to original symbol slots, including slot zero. Excluding IFUNC additionally needs unexcused selection, regular direct bytes for every object and no appended slots. [Controls](../verification/DriverDomainSymbolKindsControls.lean) include a readable IFUNC and distinct binding and type failures.

[DriverRouteReady](../verification/DriverRouteReady.lean) recovers Ready for one successful fresh GNU route. It still assumes materialization and ordering, scan guards, faithful calls, thread and hint policies, reports, replay and local selection and scan soundness. [Controls](../verification/DriverRouteReadyControls.lean) use model calls with empty output. Rust execution and writer and finish correctness remain open.

[DriverStripParity](../verification/DriverStripParity.lean) isolates the optional strip flag and given history on a stable GNU domain snapshot. Source expansion, target and settings agree through intake before gathering. [Controls](../verification/DriverStripParityControls.lean) vary strip and the output name. Batch opening and final bytes remain separate.

[DriverDomainTotals](../verification/DriverDomainTotals.lean) charges repeated paths per occurrence and bounds appended sections and symbols separately by 65536. Source correspondence, non-growth and table and name allowances remain explicit. [Tests](../verification/DriverDomainTotalsTests.lean) check duplicate billing, byte caps, suffix bounds and split overflow.

[DriverExportFit](../verification/DriverExportFit.lean) establishes the export row through growth for a successful executable selection given reported boundary rows. [Controls](../verification/DriverExportFitControls.lean) add and remove f in static and shared selections. Rust emission and the other Fits fields remain open.

[DriverDomainMissing](../verification/DriverDomainMissingDiagnostic.lean) extends the PC32 domain with bounded shared -z defs inputs. [Controls](../verification/DriverDomainMissingControls.lean) exhibit a live missing load alongside a resolved call. Refusal still needs Faithful, Threads, DrivesFor, selection and binding correspondence, live coverage and undefined-check soundness. The joint outcomes assume SystemEquivalentIfFor.

[DriverLivePcWitness](../verification/DriverLivePcWitness.lean) identifies the numbered cross-file PC32 use with the slot lookup on the concrete selection grown by [], with all atoms kept, empty slots and unchanged instructions. [Controls](../verification/DriverLivePcWitnessControls.lean) reject wrong row coordinates. Production scan and general growth correspondence remain open.

[DriverSlotTransport](../verification/DriverSlotTransport.lean) transports Enough through Chose with actual retention and arbitrary writer bits. It assumes numbered regular frameless GC-off direct PC32 selections and agreed candidates and retained reports. [Controls](../verification/DriverSlotTransportControls.lean) vary changes, retention and IFUNC. Scan completion and production correspondence remain open.

[DriverTraceFlags](../verification/DriverTraceFlagsRetained.lean) follows section flags through collection and edits. Placement assumes an unexcused selection, regular selected bytes, a valid kept atom and an independent negative frame test. [Controls](../verification/DriverTraceFlagsControls.lean) change TLS and merge bits. Disk correspondence and layout success remain open.

[SystemExampleRead](../verification/SystemExampleRead.lean) and [SystemExampleReadSecond](../verification/SystemExampleReadSecond.lean) share a section layout and check each full decoded object against its original bytes once with kernel_rfl. The stripped results follow by congrArg. These are checks on the two concrete inputs.

[DriverPositiveExampleInput](../verification/DriverPositiveExampleInput.lean) checks the packed PC32 file in order with Literal.file_bytes, checks the expected decoded object using the kernel and derives a0_is from read_a. This optimization retains the same concrete object and read theorem.

[ScanLinked](../verification/aeneas/ScanLinked.lean) lifts static placement and binding facts through ordered file and section scans. [ScanHeardWitness](../verification/aeneas/ScanHeardWitness.lean) checks repeated TLSGD and PLT32 pairs and a short split tail. The table corollary derives row coverage from stage 79 and CodeTables for loaded nonempty ordinary PROGBITS targets. Driver agreement, Setup, placement and capacity remain open. Unwind, IFUNC, dynamic slots and refusals are separate.

[DriverScanDirect](../verification/aeneas/DriverScanDirect.lean) matches ordered active RELA rows, retaining duplicates and skipping NONE. A static class table and disabled hidden calls yield a one-row PC32 step with unchanged demands. It needs reader contracts, unedited loaded input, global flags, ordinary in-image binding and successful reference scan. [Controls](../verification/aeneas/DriverScanDirectControls.lean) vary interposition, bytes, field length and symbols. Scan preparation, sufficient slots and writes remain open.

[DriverBindingOffers](../verification/aeneas/DriverBindingOffersHome.lean) supplies the definitions row from Whole, direct unedited inputs, global provenance, slot and label agreement, GNU naming, both decodes and unique surviving strong regular candidates. [Controls](../verification/aeneas/DriverBindingOffersCases.lean) vary spelling, provider and owner and test weak, absent and repeated rows. Production runs, archives, weak and missing resolution, duplicate refusal and other Fits fields remain open.

[DriverFieldTransfer](../verification/aeneas/DriverFieldTransferSection.lean) carries one ordinary PC32 row through the translated x86 writer to the opened field given settled input, ordinary lookup, bounded share, signed reach, publication, target and loader facts. [Controls](../verification/aeneas/DriverFieldTransferControls.lean) test share bounds, displacement and stale bytes. The reference witness models empty deletion. Later writes, production scanning and slot assignment remain open.

[DriverJobPair](../verification/DriverJobPair.lean) derives the interleaving of header and section stores from complete per-job histories for a checked static schedule on a fresh mapping. [Controls](../verification/DriverJobPairControls.lean) exercise switching and surviving slices.

[DriverTwicePair](../verification/DriverTwicePairBind.lean) follows the stripped GNU clash pair through strict selection and early binding failure. The two inputs supply identical definitions. Production transfer needs reader and binding soundness.

[DriverBudgetPair](../verification/DriverBudgetPair.lean) derives layout bounds from the decoded pair and AsksSystemFor given name allowances and at most four extra pieces of bounded size and alignment. [Controls](../verification/DriverBudgetPairControls.lean) check the PC32 measurements and an out-of-budget case.

[DriverMissingPair](../verification/DriverMissingPair.lean) changes one caller byte from f to g and proves reference refusal independently of archive traversal. [Clash evidence](../verification/DriverMissingPairSelection.lean) requires NoMembers, checked executably on these objects. [Routed refusal](../verification/DriverMissingPairDiagnostic.lean) also needs diagnostic checks, faithful calls, threads and driver correspondence.

[SystemExampleNumber](../verification/SystemExampleNumber.lean) builds candidate blocks in write order and checks each against the original lookup in the kernel. [SystemExampleOwn](../verification/SystemExampleOwn.lean) reuses one directory evaluation for both projections. The full sum and per-byte checks remain in place.

[DriverAliasPair](../verification/DriverAliasPair.lean) follows repeated GNU object arguments through opening and duplicate refusal with path and payload agreement. Reader and binding observations are still required for driver transfer.

[DriverEntryPair](../verification/DriverEntryPairExamples.lean) ties the selected start row to the decoded ELF entry and tests a shifted start. [DriverLoadPair](../verification/DriverLoadPairExamples.lean) checks placed ranges and mapped fields on both positive images. [DriverProtectPair](../verification/DriverProtectPair.lean) uses the same opened headers for code permissions and startup words, with controls for shared pages and partial words.

[DriverLivePair](../verification/DriverLivePair.lean) traces the unique PC32 use and target to parsed bytes. [DriverExcusePair](../verification/DriverExcusePairControls.lean) reselects both PC16 byte edits and distinguishes the cross-file exception from the same-section case. These are concrete command and input witnesses.

[DriverPositiveExampleHealth](../verification/DriverPositiveExampleHealth.lean) reuses the section and relocation checks across malformed cases without changing the health predicates.

[DriverOpenPair](../verification/DriverOpenPair.lean) derives ordered reads from the two raw GNU lookups. [DriverHomePair](../verification/DriverHomePairSelection.lean) checks all six selection comparisons on the live report and rejects a wrong provider. [DriverCopyPair](../verification/DriverCopyPairExamples.lean) checks retained caller bytes outside the patch, including single-byte edits, and shows why a whole-section copy would fail.

[DriverSignedDisp](../verification/DriverSignedDispControls.lean) checks signed PC32 reach and field encoding at both limits. [DriverInterpPair](../verification/DriverInterpPairFinish.lean) excludes PT_INTERP after a valid finish extension. [DriverNoGrowPair](../verification/DriverNoGrowPairRoute.lean) follows exact section survival in the pair model. [DriverTracePair](../verification/DriverTracePair.lean) compares retained flags with the actual ELF directory, including zero-size inputs.

[DriverDomainByteControls](../verification/DriverDomainByteControls.lean) shares checked byte, size and update facts across GNU domain fixtures.

[DriverFeaturePair](../verification/DriverFeaturePairExample.lean) shows that the PC32 output admits a meaning witness exactly for a zero forced feature mask. [DriverStartArrayPair](../verification/DriverStartArrayPairTests.lean) verifies constructor order and startup words for placed ELF64 arrays, including a populated example.

[DriverBuildIdPair](../verification/DriverBuildIdPair.lean) derives absent build-ID metadata and unchanged finish for the static GNU arguments. [DriverLatePair](../verification/DriverLatePairReplay.lean) constructs late obligations and replays the PC32 write. [DriverSlotPair](../verification/DriverSlotPairControls.lean) checks scan soundness and GOT relaxation guards on the model, including a relocation that needs a word. The concrete controls do not establish a production driver instance.

[DriverDirectLibPair](../verification/DriverDirectLibPairControls.lean) checks file and library selection from the PC32 snapshot, including damaged, missing, repeated and shared inputs. [DriverRelaDest](../verification/DriverRelaDestControls.lean) compares the last fitting four-byte placement with a one-byte overrun admitted at intake.

[DriverBssPair](../verification/DriverBssPairGNU.lean) ties the BSS boundaries to decoded LOAD limits, including alignment and a zero-length tail. [The overlap control](../verification/DriverBssPairWitness.lean) shifts the next load by one byte. [DriverExitPair](../verification/DriverExitPairControls.lean) distinguishes alias repair, cache reuse, layout failure and GOT retry. [DriverStripPair](../verification/DriverStripPair.lean) compares selection and the actual finished symbol tables on both GNU jobs.

[DriverFramesPair](../verification/DriverFramesPairExample.lean) follows regular PC32 inputs through permitted growth to absence of unwind records on the opened static image. [Controls](../verification/DriverFramesPairControls.lean) distinguish an exact frame name and a suffix. The result still requires the image and header evidence.

[EmptyPatterns](../verification/aeneas/EmptyPatternsAsked.lean) establishes pattern agreement for successful GNU reads without version scripts, direct exports, list files, default versions or export sections after expansion. [The witness](../verification/aeneas/EmptyPatternsWitness.lean) uses the same translated parse and opened ELF object. Nonempty lists, script parsing, version selection and production integration remain open.

The clash examples share checked source states, [SystemLinkMemoryProofs](../verification/SystemLinkMemoryProofs.lean) shares displacement and byte lemmas and [DriverPositiveExampleMeans](../verification/DriverPositiveExampleMeans.lean) shares proved lookups. The concrete meaning checks still run in the kernel. [DriverPositiveExampleNumber](../verification/DriverPositiveExampleNumber.lean) packs a candidate once and derives both block sums from the checked output digits.

[DriverPairDirectory](../verification/DriverPairDirectory.lean) checks allocated coverage of the returned ELF. [DriverPairHeaders](../verification/DriverPairHeadersReplay.lean) recovers layout headers from the opened LOADs and interpreter absence. [DriverPairAddresses](../verification/DriverPairAddresses.lean) follows numbered placements through both ends of the PC32 displacement and checks removing the target file.

[DriverScanSelect](../verification/DriverScanSelectRows.lean) joins the scan and selection model for the direct pair. [DriverUseHome](../verification/DriverUseHome.lean) follows its live record to the bound section and offset. [DriverTwiceBind](../verification/DriverTwiceBindStages.lean) checks strict duplicate refusal through ordered offers. [DriverNoExcuseAccept](../verification/DriverNoExcuseAccept.lean) requires success on snapshots extending the pair under the stated claim and stage contracts, exhibits a reference witness and rules out an always-refusing implementation.

[DriverOpenSelect](../verification/DriverOpenSelect.lean) recovers the route and identities from the opened pair. [DriverPairClashDomainRoute](../verification/DriverPairClashDomainRoute.lean) exhibits a run through binding to undefined-symbol refusal after renaming the use. The domain-wide driver result still assumes the object equation.

[DriverWriteJoinPair](../verification/DriverWriteJoinPair.lean) checks interleaved writes through the final field. [DriverPatchReadPair](../verification/DriverPatchReadPair.lean) reads that signed field back, restores and reapplies the patch, and checks a sign-changing edit. [DriverPairFinishStrip](../verification/DriverPairFinishStrip.lean) follows entry bytes across finish and strip modes.

[DriverContentsOwes](../verification/DriverContentsOwes.lean) rejects an unpatched write even when the file opens. [DriverFinishComplete](../verification/DriverFinishComplete.lean) checks completion for every Ready witness of the static replay with identification disabled and exhibits a reached case. [DriverDataSplitLayout](../verification/DriverDataSplitLayout.lean) checks a separate unexcused PC32 use from executable code to the second byte of writable data in another object.

[DriverApartFaithReplay](../verification/DriverApartFaithReplay.lean) exercises writer separation and a conflicting store. [DriverLayoutOwes](../verification/DriverLayoutOwes.lean) checks writable LOAD bounds and rejects a collision. [DriverTablesOwes](../verification/DriverTablesOwes.lean) checks startup bounds and direct library agreement on the same static pair.

[DriverMapFinishExample](../verification/DriverMapFinishExample.lean) compares the parsed finish with the original calls and retains a requested failure. [DriverNoUnwindHeaderExample](../verification/DriverNoUnwindHeaderExample.lean) traces the absent unwind header through emission and checks a changed program tag. [DriverRouteGuardsExecution](../verification/DriverRouteGuardsExecution.lean) exercises fresh guards and writer replay. [DriverUnifiedScopeMeaning](../verification/DriverUnifiedScopeMeaning.lean) separates success and two refusals, with the archive walk equation explicit for the missing use.

[DriverDirectInputsControls](../verification/DriverDirectInputsControls.lean) checks repeated inputs, malformed alignment and the shared-object boundary. [DriverDiskStable](../verification/DriverDiskStableOpened.lean) follows the field through the opened LOADs under the stated disk assumptions. [DriverMarksFaith](../verification/DriverMarksFaith.lean) checks early and serial marks on the pair.

[DriverObjectIdBridge](../verification/aeneas/DriverObjectIdBridge.lean) bounds section IDs from the byte cutoff and 64-byte table and connects name and group rows to storage on a 64-bit host. [Controls](../verification/aeneas/DriverObjectIdBridgeControls.lean) cover sample headers, group bounds and aliasing. Successful reads and carried fields remain premises. The cast model does not establish bytemuck, shard order, origin or caching.

ClassSteps follows the mode-aware with_gc_name_for call introduced by 4a10d4d923. The input-parse catalog translates both that call and is_eh_frame, keeping classification internal and proving return for either LLD setting.

[DriverTraceOwesPair](../verification/DriverTraceOwesPair.lean) discharges the static replay’s trace obligation from the opened file and startup state. [DriverTraceOwesControl](../verification/DriverTraceOwesControl.lean) checks an unexpected SFrame row after adding a fifth header.

[RowOrigin](../verification/aeneas/RowOrigin.lean) follows named bindings through both decodes. Surviving IDs still denote the same physical sections. COMMON and unwind records cannot supply them. [RowNames](../verification/aeneas/RowNames.lean) covers C names except LARGE_COMMON and numbered arrays including legacy spellings.

[ArrangeInputs](../verification/aeneas/ArrangeInputs.lean) identifies the delivered GNU permutation using the first live bin, no script, well-formed priority suffixes, unique copied non-array parts and delivery evidence. [ArrangeArrays](../verification/aeneas/ArrangeArrays.lean) recovers all members of one constructor family from any survivor without a first lookup or copy premise. Keep numbered suffixes. Offsets and exact size still require agreed seats and no extra bytes or alignment padding from omitted inputs or tails, including empty aligned parts. Address and header correspondence remain separate.

[DriverAppliedJobs](../verification/DriverAppliedJobs.lean) derives store interleavings and fresh static replay from atomic dispatch through the return barrier. [The controls](../verification/DriverAppliedJobsExamples.lean) reject an omitted zero store even when the final bytes agree. [DriverDataPages](../verification/DriverDataPages.lean) follows the GNU split PC32 use through page ownership and LOAD permissions and checks a packed layout that loses separation.

[HistoryStores](../verification/aeneas/IncrementalElfHistoryStores.lean) carries an ordered history of patches and full fallbacks through persisted images under the stated static and fresh obligations. [The cases](../verification/aeneas/IncrementalElfHistoryStoresCases.lean) repeat a revision, recover from a damaged seal and reject stale bytes.

[DriverDirectChoosePair](../verification/DriverDirectChoosePair.lean) checks the direct selection report and rejects a wrong provider. [DriverRegularKeepPair](../verification/DriverRegularKeepPair.lean) recovers the keep mask and live uses. [DriverFieldRangeControls](../verification/DriverFieldRangeControls.lean) checks signed PC32 writeback at both limits and outside the range.

[DriverGuardBoundCases](../verification/DriverGuardBoundCases.lean) derives the raw inputs and cold disk guards for three snapshots. [DriverMissRefuseTracePair](../verification/DriverMissRefuseTracePair.lean) reaches the undefined check with a live missing use. [DriverPairRefuseTraceModel](../verification/DriverPairRefuseTraceModel.lean) executes duplicate binding refusal and checks permissive and ordinary successes.

[IncrementalElfFailure](../verification/IncrementalElfFailure.lean) projects completed publications into the history and identifies the generation used by the next successful patch. [The controls](../verification/IncrementalElfFailureExamples.lean) distinguish private rollback from visible generation loss and exercise retries and partial cache withdrawal. Crash recovery and the retained-copy protocol remain separate.

[DriverStripClaims](../verification/DriverStripClaims.lean) checks the final bytes of the plain and stripped GNU PC32 results at the same placements. A disk with a third object exercises both commands. Only the stripped reference result equals the replay bytes.

[DriverReadPages](../verification/DriverReadPages.lean) recovers ordered segments and LOAD permissions from a successful x86-64 model write and open with representable fields. [The controls](../verification/DriverReadPagesTests.lean) exercise both startup choices and a changed permission byte. DriverDataWritten supplies the returned bytes for the split data fixture.

[DriverSharedDispatch](../verification/aeneas/DriverSharedDispatch.lean) relates the driver’s store orders to SharedWrites and identifies the settled table. [The controls](../verification/aeneas/DriverSharedDispatchExamples.lean) cover a missing return, an unowned cell, bounds and a conflict. Rust extraction, linearization and join visibility remain separate.

[DriverRouteMixMeaning](../verification/DriverRouteMixMeaning.lean) checks both guarded GNU routes on a cache miss under every legal writer interleaving for the fixed pair. The returned files differ in size but both satisfy Shows and keep the PC32 word.

[DriverDomainByteControls](../verification/DriverDomainByteControls.lean) derives local ELF field and slice equations from a checked packed image. Name and symbol-kind variants share their base bytes and retain the end-of-file controls.

[DriverDualRejectScope](../verification/DriverDualRejectScope.lean) exhibits duplicate, missing-use and successful selection results from the three raw GNU pair snapshots. It distinguishes refusal during input selection from the later undefined check.

[CacheAnswersHistory](../verification/aeneas/CacheAnswersHistory.lean) ties a hit to a specific earlier lookup with matching tables. Immutable snapshots and epoch invalidation discharge the filesystem condition. [The controls](../verification/aeneas/CacheAnswersHistoryCases.lean) reject a silent rewrite despite the same probe and offsets. Actual request coverage and index provenance remain assumptions.

[DriverProductionMissingPair](../verification/DriverProductionMissingPair.lean) recovers the live missing PC32 use from the renamed input through gather. [The stage proof](../verification/DriverProductionMissingStage.lean) carries eligible errors to refusal and keeps the write-time obligation explicit for deferred cases.

[DriverOwesUnified](../verification/DriverOwesUnified.lean) joins the output obligations through finish for the static GNU PC32 replay with identification disabled. The equivalence covers the single stated disk and command. Clearing the field preserves unwind delivery but violates contents.

[DriverScanSeeds](../verification/aeneas/DriverScanSeeds.lean) derives the ELF64 class premise and [lifts preservation](../verification/aeneas/DriverScanSeedsSections.lean) through the translated ordinary section scan for static PC32 and NONE rows. [The controls](../verification/aeneas/DriverScanSeedsControls.lean) cover interposition, IFUNC, weak flags and GOTPCREL exclusion. The fixed-address records and file observations are supplied. Outer Rust setup, EH dispatch, parallel combination and slot sufficiency remain separate.

[DriverDataWritten](../verification/DriverDataWritten.lean) follows the split GNU pair through write, reference finish, open and signed PC32 readback. The reference bytes satisfy Means without a driver equivalence premise. A candidate satisfying the stated claim must return a result satisfying Shows.

[DriverBindOrdinaryPair](../verification/DriverBindOrdinaryPair.lean) derives the ordinary strong homes and strict duplicate refusal. [DriverRawNoDynControls](../verification/DriverRawNoDynControls.lean) tests raw input isolation with a spare shared object, repeated input and malformed bytes. [DriverProductionGuards](../verification/DriverProductionGuards.lean) checks GC overlap and recording guards for the stripped case under the stated layout and reached-call equations.

[DriverPositiveExampleValid](../verification/DriverPositiveExampleValid.lean) uses checked byte reads and section extracts for both examples. [The audit](../verification/DriverPositiveExampleAudit.lean) checks individual obligations in the kernel, retaining the map and field proofs.

[DriverScopeDisk](../verification/DriverScopeDisk.lean) transports pair opening and reference behavior using the two disk observations. [The claim](../verification/DriverScopeDiskClaim.lean) isolates the remaining output and refusal obligations for the stated scope. [DriverPairEquality](../verification/DriverPairEquality.lean) recovers the loaded PC32 target from Shows and characterizes which mapped bytes a finish must preserve.

[DriverDiagLive](../verification/aeneas/DriverDiagLive.lean) recovers a packed candidate from the global and file rows. [The controls](../verification/aeneas/DriverDiagLiveControls.lean) exercise live and discarded PC32 uses and policy changes. A returning serial diagnosis still needs resolver consistency, input coverage, foreign calls and capacity. The existing diagnostic fixture now supplies the GNU validation and unwind-name calls for its unnamed sections. [DriverPositiveDiag](../verification/aeneas/DriverPositiveDiag.lean) checks the serial success path without candidates and keeps the empty required-list contract explicit.

[DriverDirectKnowsWitness](../verification/DriverDirectKnowsWitness.lean) recovers the ordinary GNU selection report under successful regular selection and nonweak reference owners. The pair is unexcused. Removing the winner for f breaks agreement even when marks and inputs are unchanged. [DriverDecodedRange](../verification/DriverDecodedRange.lean) checks raw RELA links, symbol slots and disjoint PC32 spans across the tables for a selected section. Binding, placement and buffer capacity remain inputs.

[DriverRoutePages](../verification/aeneas/DriverRoutePages.lean) counts permission runs for nonempty allocated PROGBITS with flags 2 or 6. [The handover](../verification/aeneas/DriverRoutePagesPass.lean) tracks an optional separate header LOAD and the writer bounds after successful placement. The proof assumes the stated alignment, reservation, header and site conditions. It does not establish assignment success or the opened output.

[DriverReadIdentity](../verification/aeneas/DriverReadIdentity.lean) recovers indexed shard order from the translated GNU object reader and the recorded group bounds. [The cases](../verification/aeneas/DriverReadIdentityControls.lean) check empty and interleaved shards. Successful standalone reads, field copying and storage lookup remain explicit premises.

[DriverProductionOutcome](../verification/aeneas/DriverProductionOutcome.lean) relates the selected writer bytes to completion and the runtime commit on the ordinary local static GNU path. The control programs cover one staged regular file with no optional side effects, a fresh destination, no race and standard rename semantics. The diagnostic count and rename result are external facts.

[DriverReachedRouteModel](../verification/DriverReachedRouteModel.lean) checks ordinary x86 settlement and replay for success, duplicate and missing definitions in the three-snapshot model. [DriverPlacedReachSplit](../verification/DriverPlacedReachSplit.lean) derives signed PC32 reach from placed extents for the prepared writable split and tests both endpoints and overflow. [DriverRawEligibilityOutcomes](../verification/DriverRawEligibilityOutcomes.lean) covers stripped operands and the three outcomes under the two conversion-byte exclusions and disk bounds.

[DriverResolvedHome](../verification/aeneas/DriverResolvedHome.lean) follows selected indices through shard and settle tables to nonlocal ELF rows for direct inputs. It assumes the successful operations and table laws. The match to the GNU reference and regular surviving owners remains open.

[DriverProductionPublish](../verification/aeneas/DriverProductionPublish.lean) connects static jobs to the settled file. [The PC32 witness](../verification/aeneas/DriverProductionPublishLive.lean) obtains the four-byte word 1 from the returned slice over a copied zero. Job traces, later write exclusion, placement, memory and join guarantees, and reader correspondence remain premises.

[DriverPassKeepControls](../verification/aeneas/DriverPassKeepControls.lean) checks no-GC retention and empty COMDAT masks for ordinary direct inputs, including negative controls for repeated groups and invalid members. [DriverProductionRootBald](../verification/aeneas/DriverProductionRootBald.lean) relates indexed eager reads to parsed files and preserves symbol lookup under origin stamping. The parser and later calls remain parameters.

[IncrementalElfWrites](../verification/aeneas/IncrementalElfWrites.lean) relates translated mapped patch windows to byte preservation outside pieces and the stamp. [IncrementalElfMove](../verification/aeneas/IncrementalElfMove.lean) derives move evidence from replacement writes for fixed lengths and nonempty extents. The examples use a test digest. Allocation, padding, call order and actual OS stores remain outside the proof.

[DriverInputScheduler](../verification/DriverInputScheduler.lean) proves coverage from indexed dispatch and a panic-free join. [Drain](../verification/DriverInputSchedulerDrain.lean) accounts for first writes, worker errors and missing slots. [The iterator adapter](../verification/aeneas/DriverInputSchedulerMap.lean) uses ParModel and assumes the worker projection. Rust synchronization remains outside the model.

[DriverDrainExtract](../verification/aeneas/DriverDrainExtract.lean) checks preservation of strict shard errors at the collection boundary. [DriverMergeErrorExtract](../verification/aeneas/DriverMergeErrorExtract.lean) checks the ordered merge and strict refusal. Both use focused MIR projections and require a correspondence for the concrete shard and caller. [DriverSettleExtract](../verification/aeneas/DriverSettleExtract.lean) checks the oversized output branch and map arguments under explicit metadata and replacement contracts. These projections cover normal returns.

[IncrementalElfCoverage](../verification/aeneas/IncrementalElfCoverage.lean) traces moved file occurrences and archive owners through the ordered replacement passes. [The cases](../verification/aeneas/IncrementalElfCoverageCases.lean) cover duplicate paths and owner changes. The callback, aligned masks and ordered execution remain assumptions.

[IncrementalElfNames](../verification/aeneas/IncrementalElfNames.lean) proves clear and found for ordinary strong definitions, including promotion across files. [IncrementalElfLeadsCases](../verification/aeneas/IncrementalElfLeadsCases.lean) follows repeated direct PC32 calls through rewritten fields and forwarding jumps. The proofs assume scan and reference inventory correspondence, placement, disjoint fixups and installed thunk bytes. Physical publication remains open. No CI job compiles `IncrementalElfNamesFound`, `IncrementalElfLeads`, `IncrementalElfLeadsCases` and what they need for the second and third step ([list](../verification/aeneas/unchecked.txt)). They last held on 2026-12-30.

[IncrementalElfRetained](../verification/aeneas/IncrementalElfRetained.lean) and [its example](../verification/aeneas/IncrementalElfRetainedExample.lean) supply roots, own, names, spare and there for direct strong work-list owners without GC. The table projections, scans, binding, callbacks and settled-to-laid bit comparison remain assumptions. Composition of all Checked fields for one concrete linker run remains open.

[DriverProductionParse](../verification/aeneas/DriverProductionParse.lean) derives a present GNU object for plain sections excluding both GCC LTO prefixes under the read and validation premises. [DriverProductionCarry](../verification/aeneas/DriverProductionCarry.lean) carries its symbols and ordered relocation rows to the stage representation. [DriverProductionMaterialize](../verification/aeneas/DriverProductionMaterialize.lean) projects the selected live objects in order. The Rust outer loops, wrapper assignments, foreign storage and parallel collection still need a correspondence.

[DriverProductionObserve](../verification/DriverProductionObserve.lean) derives clean loaded traces from local caller equations on three GNU snapshots. [The controls](../verification/DriverProductionObserveControls.lean) check branch eligibility, rejection of later errors and refusal without a writer. Concrete native calls, worker correspondence, layout, mapped access and publication remain premises.

[DriverProductionFeatures](../verification/aeneas/DriverProductionFeatures.lean) follows symbol features into the ordinary-file premise. [DriverProductionFlags](../verification/aeneas/DriverProductionFlags.lean) checks static GNU locality, and [DriverProductionSlots](../verification/aeneas/DriverProductionSlots.lean) transports PC32 demands through finish and GOT merge. The proofs assume compatible scan columns, collection order and the caller projections.

[DriverResolvedStrong](../verification/aeneas/DriverResolvedStrong.lean) recovers direct strong providers from reached shard walks. [DriverProductionEligibility](../verification/aeneas/DriverProductionEligibility.lean) checks the closed ordinary binding premise, including unused declarations. [DriverProductionDuplicate](../verification/aeneas/DriverProductionDuplicate.lean) traces strict collisions to a conditional bind refusal. [DriverProductionRefusal](../verification/aeneas/DriverProductionRefusal.lean) connects the serial PC32 diagnosis to the reached guard. These require corresponding stage calls, table projections and ordered collection.

[DriverReportExtract](../verification/aeneas/DriverReportExtract.lean) checks the shared Clashes implementation. The ordinary strict GNU case appends a duplicate error under row, metadata, string and vector room conditions. Its shared catalog projection is separate from the ELF shard walk.

[DriverInputGroups](../verification/aeneas/DriverInputGroups.lean) connects direct GNU group control to indexed ranks and scheduler coverage. [DriverDirectOrigins](../verification/aeneas/DriverDirectOrigins.lean) establishes the initial parser origin before the supplied rank. [DriverProductionNames](../verification/aeneas/DriverProductionNames.lean) checks exact spelling through numbering for the selected observations. The borrowed inputs, foreign lookups, scan callbacks, successful join and outer origin assignments remain premises.

[MaterializeExtract](../verification/aeneas/MaterializeExtract.lean) checks the actual direct-object arm and no-LTO loop. It preserves the whole input object and origin in order, including duplicate occurrences, and produces no IR indices. The extracted LTO helper stays external. [The controls](../verification/aeneas/MaterializeExtractCases.lean) cover the direct path. Parallel scheduling and the connection to live caller selection remain open.

[DriverReadJoin](../verification/aeneas/DriverReadJoin.lean) derives ordered GNU reads from the reference interpretation and carries the same parsed files through origin stamping, indexed RELA lookup and live traversal. [The snapshots](../verification/aeneas/DriverReadJoinSnapshots.lean) cover success, missing and duplicate cases. The caller still supplies the ordinary input restrictions, validation, storage and matching live mask.

[IncrementalElfJoined](../verification/aeneas/IncrementalElfJoined.lean) connects the strict detector, promotion scan, no-GC inventory and ordinary direct PC32 buffers for one command. [The live example](../verification/aeneas/IncrementalElfJoinedCases.lean) checks two retained calls through a forwarding jump. [IncrementalElfApply](../verification/aeneas/IncrementalElfApply.lean) derives ordered put traces from the freed-room and plain-section MIR paths, including early errors. The byte plan, external state, inventory and writer contracts remain conditional. These results do not prove persistent OS writes. No CI job compiles the `IncrementalElfJoined` modules ([list](../verification/aeneas/unchecked.txt)). They last held on 2026-12-30.

[DriverProductionRetry](../verification/aeneas/DriverProductionRetry.lean) derives first-round termination for an ordinary scriptless static GNU PC32 route under the scan, GOT and absent RELR conditions. The joined result uses low allocated sections and no unwind header. The caller projections and returned address remain assumptions.

[DriverEagerOrigin](../verification/aeneas/DriverEagerOrigin.lean) checks the archive-length and rank setters. [The direct bridge](../verification/aeneas/DriverEagerOriginDirect.lean) relates a fresh eager parser result to a zero archive length and the indexed rank, preserving the native bit and extraction order. The MIR projection checks both arithmetic modes. Successful parser, key and storage conditions remain premises.

[DriverMapExtract](../verification/aeneas/DriverMapExtract.lean) checks fresh map offsets, preparation and the branch to mapping. [DriverMapReturn](../verification/aeneas/DriverMapReturn.lean) follows normal returns for unprepared, unsplit, non-streaming Linux output of 1–65535 bytes. The proof assumes stable exclusive mapping of the newly extended empty file, successful metadata allocation and the stated library and threshold contracts.

[DriverPrepareLoaded](../verification/DriverPrepareLoaded.lean) follows direct objects through the production cutoff and the prepare_loaded call. [DriverEagerPopulation](../verification/DriverEagerPopulation.lean) preserves file order and indices under the aligned eager selector and report contracts. [DriverIndexedBodies](../verification/aeneas/DriverIndexedBodies.lean) derives the eager keep loop and sequential collection through the returned index vectors. The projections assume normal completion of library calls and exclude lazy resolution and parallel collection.

[IncrementalElfWritten](../verification/aeneas/IncrementalElfWrittenStep.lean) joins the plain-section puts and forwarding jump to one published logical queue and the retained PC32 observations. [The live case](../verification/aeneas/IncrementalElfWrittenCases.lean) covers two callers and a moved body. It requires the saved revision, layout, manifest, room and delivery projections. Physical persistence remains open. No CI job compiles the `IncrementalElfWritten` modules ([list](../verification/aeneas/unchecked.txt)). They last held on 2026-12-30.

[DriverClashesBridge](../verification/aeneas/DriverClashesBridgeJoint.lean) connects the GNU symbol walk and duplicate reporter when they see matching inputs. The joint sample checks the duplicate diagnostic and both file positions. [DriverDiagClosed](../verification/aeneas/DriverDiagClosed.lean) derives empty candidates and serial diagnostic success from the reached GNU job and strong providers, with separate bounds and reader contracts. Slot assignment and the subsequent scan remain open.

[DriverLoadedObjects](../verification/aeneas/DriverLoadedObjectsIntake.lean) joins the direct eager selector to both translated materializers, preserving occurrence indices through the IR overwrite. It requires consistent flags, the ordinary report contracts and the supplied run and expansion equations. [DriverFinishBridge](../verification/aeneas/DriverFinishBridgeBind.lean) fills the strict GNU bind continuation from projected shard errors given the payload permutation and preflight trace. [DriverDrainBridge](../verification/aeneas/DriverDrainBridge.lean) derives ordered publication from reached shard walks under strict settings. The walk arguments and reporter projection are still premises.

[DriverProductionDeferred](../verification/aeneas/DriverProductionDeferred.lean) follows a deferred TLS resolver through global slots to PC32 refusal in the x86 section writer. [LinkSlotSingle](../verification/aeneas/LinkSlotSingle.lean) derives wrapping suffix counts from the successful checked counts for both small-file shapes.

[DriverWriterShortcut](../verification/DriverWriterShortcut.lean) projects the absent dynamic, IFUNC, interpreter and frame jobs from the normal writer return. The MIR check fixes the four layout fields and branch targets. Content and image construction remain call boundaries. [DriverQuietReports](../verification/DriverQuietReports.lean) supplies the reporting and tracing contracts for the routed quiet path through prepare_population, including the disabled timer callback. It assumes the prior successful selection.

[DriverMapSettled](../verification/aeneas/DriverMapSettledResult.lean) relates fresh header sizing and the synchronous length change to the returned mapped image, assuming exclusive file access and the mapping contracts. [DriverProductionApplyTables](../verification/aeneas/DriverProductionApplyTablesPlaced.lean) preserves value and flag rows in the x86 section applier at a placed static copy job. The caller still supplies the fixed GNU snapshot and file alignment.

[DriverBindOrigins](../verification/aeneas/DriverBindOrigins.lean) derives shared binding and strong rows from the stamped GNU inputs and reached walk. [DriverBindNumbering](../verification/aeneas/DriverBindNumberingFresh.lean) follows the serial keyless numbering path through ordered collection and name lookup. [DriverBindRegions](../verification/aeneas/DriverBindRegions.lean) carries that index through rebase to disjoint walk regions. These results retain the successful child calls, key and file ordering, and allocation bounds. The wrapping proof covers scalar numbering, excluding the bitmap rank operations.

[DriverClashJoin](../verification/aeneas/DriverClashJoin.lean) follows a duplicate from the GNU reporter push through ordered drain and the strict bind refusal. If the final check is reached, its permutation contains the same error with the place suffix. Earlier exit still refuses. The proof requires two surviving located strong rows, matched worker views, the reached collection and the strict policy.

[DriverScanPrograms](../verification/aeneas/DriverScanPrograms.lean) constructs ordered jobs from the same direct GNU reader and rules out dynamic slots under the merged binding contract. [DriverScanTargets](../verification/aeneas/DriverScanTargetsPlaced.lean) checks the PC32 range and loaded-reader guard against placed rows. The reader and placement contracts still come from the caller.

[DriverDriveRefusal](../verification/aeneas/DriverDriveRefusal.lean) connects fresh GNU intake, implicit arguments and the ordinary duplicate and undefined errors through script location. [DriverReadRanks](../verification/aeneas/DriverReadRanks.lean) follows the origin setters and ranks on ordered reads. [DriverScanText](../verification/aeneas/DriverScanText.lean) and [DriverScanUses](../verification/aeneas/DriverScanUses.lean) check the scanner’s ELF64 views and PC32 uses given the reached walk and indexed flags.

[DriverPcDefaults](../verification/aeneas/DriverPcDefaults.lean) checks the ordinary GNU address defaults. [DriverPcHosts](../verification/aeneas/DriverPcHosts.lean) derives the serial placement hosts and checks their coverage on the PC32 path with empty RELRO and BSS. The results depend on the fixed input, placement and caller contracts.

[DriverRawGroups](../verification/aeneas/DriverRawGroupsResolution.lean) derives the empty group and exclusion guards for regular GNU objects given successful parser reads and the cross-stage field copies. [DriverOnepassRoute](../verification/aeneas/DriverOnepassRoute.lean) follows the no-plan eager path to the live selector. [DriverEagerSelection](../verification/aeneas/DriverEagerSelectionPath.lean) recovers the all-true mask from the translated eager inputs and checked control paths. This route assumes bounded length, normal returns and no expression expansion.

[DriverResolutionState](../verification/aeneas/DriverResolutionState.lean) traces the projected calls from GNU resolve_finish to serial diagnosis. [DriverAliasState](../verification/aeneas/DriverAliasStateProof.lean) preserves resolution across the discarded alias traversal. [DriverSectionEditsState](../verification/aeneas/DriverSectionEditsState.lean) checks the section edit fast returns on live state. [DriverQuietLto](../verification/aeneas/DriverQuietLto.lean) supplies the empty-name LTO check on the fresh direct path. These results use normal control and typed writes with explicit contracts for the remaining calls.

[DriverBinderQuiet](../verification/aeneas/DriverBinderQuiet.lean) follows the two quiet GNU binder returns. [DriverBinderInstall](../verification/aeneas/DriverBinderInstall.lean) discharges the install writeback for an absent script. [DriverQuietRequired](../verification/aeneas/DriverQuietRequiredDiag.lean) supplies the translated empty required-symbol policy for serial diagnosis. These are separate results for the reached calls. They do not establish the full caller execution.

[DriverEagerSelected](../verification/aeneas/DriverEagerSelectedCaller.lean) supplies the live selector equation for the reached direct GNU population call, preserving occurrence order and the split between forced and extraction-only roots. The report writer is still a separate obligation. [DriverProductionApplyValue](../verification/aeneas/DriverProductionApplyValue.lean) derives the same nonzero address for the placed plan and the x86 applier from a regular direct global. It requires the binding, placement and file-slot projections, an unswept symbol and room for the additions.

[DriverImageEditsBridge](../verification/aeneas/DriverImageEditsBridge.lean) checks the disabled x86 image-edit path before digesting and the unchanged bytes on its normal return. [DriverReservedState](../verification/aeneas/DriverReservedStateBind.lean) follows the first x86-64 machine field into the reserved-symbol return and the GNU marker bypass, preserving both resolution tables. These proofs cover the selected normal control paths and assume the surrounding calls are reached.

[DriverBinderResult.ordinary](../verification/aeneas/DriverBinderResult.lean) follows the successful GNU `WithoutGc` binder return through bounds, provides and installation. The shard proof connects the COMMON flag to the walk and gather. The normal trace still requires the successful constructor inputs, per-row provenance and the cross-extraction projections.

[DriverAppliedWord.production](../verification/aeneas/DriverAppliedWord.lean) carries the placed ordinary GNU PC32 global through the resolver row and four stores. Readback assumes a compatible job trace. The proof takes the placement, assignment and resolver projections as inputs.

[DriverDriveMember.intake](../verification/aeneas/DriverDriveMember.lean) supplies the direct member step from `append_member` and the first fresh x86-64 object header. The setup, implicit arguments, quote condition and loaded inputs remain separate obligations.

[DriverBindTables](../verification/aeneas/DriverBindTables.lean) links stamped objects to initial COMDAT masks and live reference rows. [DriverNumberedOrigins.batch_twice](../verification/aeneas/DriverNumberedOrigins.lean) locates two surviving offers under keyless serial numbering. [DriverDiagnoseJoin.driver](../verification/aeneas/DriverDiagnoseJoin.lean) carries the reached resolution through the live required-symbol diagnostic. The proofs retain the row correspondence, scheduling and projection assumptions of their individual stages.

[DriverNoInterpreter](../verification/aeneas/DriverNoInterpreter.lean) checks the interpreter name index for the GNU PC32 pair. [DriverNoIPLT.guard](../verification/aeneas/DriverNoIPLT.lean) follows empty IFUNC tables and [DriverNoDynamicInfo](../verification/aeneas/DriverNoDynamicInfo.lean) traces the dynamic metadata condition. These discharge separate writer guards under their scanner, layout and transfer premises.

[DriverPostApply](../verification/aeneas/DriverPostApply.lean) traces the quiet post-resolution return. [DriverPostEdit](../verification/aeneas/DriverPostEdit.lean) follows the GNU no-edit path through the options move with GC disabled and replay absent. Rank scheduling and later scan admission remain open.

The ELF `input-parse` catalog now checks [DriverObjectIdBridge](../verification/aeneas/DriverObjectIdBridge.lean), its row and ordinary-object lemmas, and its controls in dependency order.

[DriverDriveSetup.fresh](../verification/aeneas/DriverDriveSetup.lean) supplies setup for fresh regular GNU output under the stated file and worker assumptions. [DriverLivePopulation](../verification/aeneas/DriverLivePopulation.lean) connects direct selection and quiet reporting to the eager IDs. Parser and worker correspondence remain inputs.

[DriverPcDispatch](../verification/aeneas/DriverPcDispatch.lean) follows the serial PC32 dispatch and borrowed placement walk. [DriverPcPlaced](../verification/aeneas/DriverPcPlaced.lean) carries ordinary hosts through assignment and header placement under the static GNU layout assumptions. Classification and complete image identity remain separate.

The GNU PC32 proofs cover [serial items](../verification/aeneas/DriverPcItems.lean), [handoff to the merge step](../verification/aeneas/DriverPcHandoffHosts.lean), [merge and COMMON](../verification/aeneas/DriverPcCombinePair.lean), [metadata](../verification/aeneas/DriverPcMetadata.lean) and [empty `.bss` removal](../verification/aeneas/DriverPcRetention.lean). These results use individual normal-path projections and the PC32 host witness. The individual cuts do not establish a complete `bin_finish` execution.

[DriverRefusalRows.reached](../verification/aeneas/DriverRefusalRowsGNU.lean) follows the renamed GNU caller from successful object reads to its RELA row. [DriverRefusalWeak.gnuPair](../verification/aeneas/DriverRefusalWeak.lean) tracks the missing spelling through the shard walk and settled diagnostic tables. Each keeps its own program and stage correspondence premises.

[DriverPcCombinedHandoff](../verification/aeneas/DriverPcCombinedHandoff.lean) connects serial placement to the merge and COMMON return at `bb393`. [DriverPcMetadataJoin.through](../verification/aeneas/DriverPcMetadataJoin.lean) carries those placements through the metadata step to `bb607`. Both retain the normal-path and caller assumptions of the component proofs.

[DriverPcFinalBin.finish](../verification/aeneas/DriverPcFinalBin.lean) follows the GNU `bin_finish` tail from the metadata edge through `Ok(Bin)`. Its PC32 witness projects the returned vector into placement under the stated prefix and normal-path assumptions.

[DriverClassifiedFeeds](../verification/aeneas/DriverClassifiedFeeds.lean) supplies the fourteen per-header decisions for the two PC32 objects. [DriverPcDispatched.dispatched](../verification/aeneas/DriverPcDispatched.lean) follows the borrowed rows through the serial placement path to the merge step. The six ordinary placements include both empty BSS inputs.

[DriverPostPolicy.direct](../verification/aeneas/DriverPostPolicyBridge.lean) checks the normal GNU nonrelocatable policy return, the no-exports route and the lazy-field updates. Parser projections, earlier CTF success and the resolution result remain inputs.

[DriverPlacedWord](../verification/aeneas/DriverPlacedWord.lean) uses the GNU assignment and serial placement rows for the ordinary PC32 word. Readback still requires coherent placement and symbol projections, visible LOADs and a compatible publication trace.

[DriverRefusalJoined.refused](../verification/aeneas/DriverRefusalJoined.lean) connects the renamed GNU caller’s live PC32 row to the settled undefined global for `g` on the two-object input. This is a local refusal witness with explicit production and projection premises.

[DriverRefusal.refuses](../verification/DriverRefusal.lean) covers missing references and both duplicate cases under the selected-shard and diagnostic correspondence assumptions. [DriverRefusal.Direct](../verification/DriverRefusalDirect.lean) supplies the direct model and two-object witnesses. Its inputs still require read, offer and row agreement.

[DriverPcLast.onMarked](../verification/aeneas/DriverPcLast.lean) joins the PC32 metadata exit to the returned bin and layout. The witness retains both tables and all six placements. Stable and nightly observations are related by source role under the normal-call assumptions.

[DriverPcSerial.produce](../verification/aeneas/DriverPcSerial.lean) follows the two-mask GNU PC32 dispatch from classified feeds to the marked return at `bb607`. It passes the actual borrowed rows through merge, COMMON and metadata, under the stage assumptions.

[DriverRefusalReturns.reported](../verification/aeneas/DriverRefusalReturns.lean) derives the GNU missing-pair diagnostic error from finite candidate walks and reads. It discharges `Job.Returns` for the specified single-global path under the pair and access contracts. The diagnostic primitives require successful creation of the line cache and the lazy cache of excluded names. With an empty ignore list the Rust code skips the set lookup, so the proof needs no contract for that lookup.

[DriverBoundPair](../verification/aeneas/DriverBoundPair.lean) The two live PC32 definitions use the same joined GNU reads. [DriverDiagnosedBinder](../verification/aeneas/DriverDiagnosedBinder.lean) The reached binder hands its resolution to live diagnosis and the slot stage. [DriverIndexedClash](../verification/aeneas/DriverIndexedClash.lean) The indexed duplicate proof keeps one driver invocation through the reporter.

[DriverWriterAbsent](../verification/aeneas/DriverWriterAbsent.lean) connects the three absent guards to the short writer path for the GNU PC32 pair. [DriverIntakeJoin](../verification/aeneas/DriverIntakeJoin.lean) joins the member, implicit-input and refusal paths at the same call.

[DriverCommonBridgeDiagnosis](../verification/aeneas/DriverCommonBridgeDiagnosis.lean) traces the PC pair’s COMMON bit through diagnosis and restoration. [DriverProviderPair](../verification/aeneas/DriverProviderPair.lean) identifies the strong provider at the PC32 use under the reader and walk contracts. [DriverPostDispatch](../verification/aeneas/DriverPostDispatch.lean) connects serial dispatch to the edit path when replay is absent.

[DriverEarlyClassify](../verification/aeneas/DriverEarlyClassify.lean) proves the early return for the two direct refusal traces. [DriverScanJoin](../verification/aeneas/DriverScanJoin.lean) connects the placed GNU files to the parsed caller and PC32 flags.

[DriverColdIntake](../verification/aeneas/DriverColdIntake.lean) connects a cold setup with live intake for the GNU pair with `-s`. [DriverPcToPlaced](../verification/aeneas/DriverPcToPlaced.lean) carries the returned bin through ordinary assignment to the placed word and checks the two strip requests.

[DriverRefusalWork](../verification/aeneas/DriverRefusalWork.lean) derives the refusal work vector from gathered IDs and settlement for the selected pair. [DriverRefusalWorkBounds](../verification/aeneas/DriverRefusalWorkBounds.lean) checks why the saved cursor must use the length after taking bounds.

[DriverRefusalTables](../verification/aeneas/DriverRefusalTables.lean) follows the guarded diagnostic read on the GNU pair. Its refusal proof avoids assuming that structural headers call section disposition. Allocation length, callback semantics and the selected job remain premises.

[DriverFreshZeros.staticReplay](../verification/DriverFreshZeros.lean) starts from an empty file with successful
extension and mapping. After any zero touches finish, bounded disjoint writers see zeros at their targets.
Unwritten gaps in the requested prefix remain zero before identification. The [cases](../verification/DriverFreshZerosExamples.lean)
include an interior hole. File reuse and separate tail overlays are outside this model.

[DriverFreshExits.drivesFor](../verification/DriverFreshExitsRoutes.lean) rules out repair, selection reuse and bitcode
for the fresh two-object GNU command, given the cache and object guards. The [cases](../verification/DriverFreshExitsCases.lean)
exercise loaded arguments, cache hits and failing calls. Relate the guards to production storage, options and input bytes,
then discharge the remaining schedule, foreign call, replay and output obligations.

[DriverRouteEvidence.drivesFor](../verification/DriverRouteEvidence.lean) joins the direct static x86-64 layout route
with replay of checked calls. It rules out retries, PPC64 replanning and branch optimization on that path.
The [two-object witness](../verification/DriverRouteEvidenceWitness.lean) exercises the route with model stages.
Supply the Rust guards and data, a consistent observed schedule, and coverage and failure facts for the remaining sites.

[DriverThreadsReplay](../verification/DriverThreadsReplay.lean) realizes every mixed trace with a writer index per store
(stream 77). Relate production job order, zero initialization and visibility after join to the same schedule.
For streams 89 and 125, [DriverExtent](../verification/DriverExtent.lean) recovers the extent from a successful write
and [DriverOpenStatic](../verification/DriverOpenStatic.lean) opens its static ELF bytes. Supply bounds, final header fields,
job success and equal startup endpoints for the actual layout. The [static table proof](../verification/StaticNoDynamicTables.lean)
covers empty arrays without PT_DYNAMIC (124). The [trace proof](../verification/TraceCoverage.lean) covers untraced input
without PT_GNU_SFRAME (129). Nonempty arrays, SFrame sorting and synthetic rows remain open.

**Command and input order.** [ScriptOptions](../verification/LinkReferenceScriptOptions.lean) covers how GNU
`-T` and `--script` consume operands, preserve input order and reject duplicate or missing operands (90b).
Script dispatch and layout remain separate. For direct regular objects, [DirectInputOrder](../verification/DirectInputOrder.lean)
preserves repeated paths through opening and ordered expansion (128). Supply the worker contract and slot coverage.
[ParseOrigin](../verification/ParseOrigin.lean) gives the pre-load-order tags and archive path length (79).
Archive preparation still sets load order and extraction bits.

**Dropped sections and fixed patches.** [BindOrphans](../verification/BindOrphans.lean) proves the local duplicate
diagnostic and site order given the caller's orphan list (81). Connect that list and the winner table to selection
and propagate errors through the driver. [PatchField](../verification/PatchFieldAgreement.lean) proves agreement for
decoded exact-width relocation writes and preserves bytes outside the writes (93). Connect the operations to Rust
planning and validation, then cover mixed sections and wider instruction windows.

A stage is finished when its statement is proved for the shipped code, apart from
assumptions that stream 10 lists. Existing proofs cover parts of 80, 81, 86, 87 and 90:
read [what connects them to Rust](aeneas.md#what-connects-the-proofs-to-rust) first.

**Stream 86, now:** Bald scans [a whole file](aeneas.md#small-crates-from-one-catalog) whose loaded relocations the
reference accepts without an error, and asks for no GOT slot. [What this assumes](#stream-10-rust-equivalence).
The two parts of `ScanClaim` are reduced to one fact about Bald each, `reports` and `Scans` (below).

For links with shared libraries it is proved [what one relocation, a section and a file note](aeneas.md#small-crates-from-one-catalog) if a library defines its symbol, and that
the reference plans the same. State new theorems about the scan like this, with "no GOT slot" as a special case.

The code of the scan should not get slower to suit Aeneas, so the fork changes instead.

**Stream 86 stopped here** on 2026-12-26. [held_of](../verification/aeneas/ScanHeld.lean) proves that the object of the parser holds what the scan needs of it, and
[linked_scanned](../verification/aeneas/ScanLinked.lean) applies `file_scanned` to it, for a static link at fixed addresses without IFUNCs. `Reads.relocations` is about the tables that the file itself has. What is left, in this order:
- `reports`: stream 81 proves that the global of such a name has rank 0 and a strong reference (`Whole.needed`), and `candidates_exact` in ShardLists has the list. `undefined-diagnose`
  has to take the shared types first (`shared = true`), so that `Unmet` and `undefined_refused` are about the same object.
- Then `Sent`, `Closed` and how the driver calls the scan for all files, which leads from `linked_scanned` to `Scans`.

**Next**
- A reference to a value that holds borrows cannot stay alive in a loop yet.
  [Small examples](https://github.com/kevinheavey/aeneas/blob/claude/nested-shared-86/tests/src/nested_shared.rs).
- `program_section` and `library_section` say what a section of an executable and of a shared library
  [notes](aeneas.md#small-crates-from-one-catalog), and `file_notes` what a whole file does. If the tables of the link hold
  these notes, the slots are [enough for the link](claim-stages.md#slots) (`link_enough`). That they do (which slots relocations
  share, copies, dynamic relocations) belongs to stream 123. `frame_notes` says what `.eh_frame` notes.
- Prove `ScanClaim`. `refuses_of` in [RefusedUses](../verification/aeneas/RefusedUses.lean) (no example yet) derives `refuses` from stages 79 to 82 and one fact about Bald (`reports`):
  it refuses a link if a relocation of a loaded section that it keeps uses a name without a definition (`Unmet`). `diagnose_live_undefined` in `bald-undefined-diagnose` does so
  before the scan, and in GNU mode it is proved [that the link then ends with an error](aeneas.md#small-crates-from-one-catalog) (`undefined_refused`). These steps lead from there to `reports`:
  - The global of such a name has `WeakUndef`, rank 0 and a strong reference (`strong`), and its number is in the list `undefined` or past its end. `weakOnly` in `Unmet` says that
    some object needs the name. Stream 81 has to deliver this, since `Bound` does not mention ranks or references, and `candidates_exact` in
    [ShardLists](../verification/aeneas/ShardLists.lean) has the list. A static link has no `Dynamic` or `DiscardedCommon`.
  - A section that is loaded and that Bald keeps is `Placed`: no option or script removes it, and `bald-undefined-collect` sees the sections that GC dropped.
  - Both translations describe the same files, tables and options, and the options of a static link waive no undefined name.

  In LLD mode the uses are not covered, and no stage claim needs them.
- The scan accepts a reference to a `__tls_get_addr` that no input defines, and Bald refuses the link only when it applies the relocation, so
  `ScanClaim.refuses` is about the whole link. It is proved that the loop over a loaded section returns an error at a
  symbol with the flag `DEFERRED` (`section_deferred` in [ApplyDeferred](../verification/aeneas/ApplyDeferred.lean)), and that `global_slot`
  gives a `DeferredUndef` name of value zero this flag (`deferred` in [LinkSlotDeferred](../verification/aeneas/LinkSlotDeferred.lean), without
  the `MIXED_TLS` variant).
- `scan_complete_of` in [ScannedRows](../verification/aeneas/ScannedRows.lean) (no example yet) derives `ScanClaim.complete` from `Scans`: the scan refuses no link whose files
  are `Scannable`. `Linking.scannable` proves that all files of a link are: each relocation of a loaded section has an ordinary type or belongs to a thread-local access
  that the reference makes shorter. This is about the files as Bald reads them, not the edited copies (`prepared_served` in
  [LinkPreparedRows](../verification/LinkPreparedRows.lean)). It leaves out links with `--wrap`, `.eh_frame`, and sections that no linker copies. The reference
  also checks that relocations start inside their section and that a thread-local access names a thread-local symbol, and `Served` says so of the original rows.
  For the shipped code `file_scanned` in [ScanHeard](../verification/aeneas/ScanHeard.lean) proves `Scans` file by file. What joins the two, and what is left:
  - For each file of a link that the reference reads, `linked_scanned` in [ScanLinked](../verification/aeneas/ScanLinked.lean) joins them. It gets the object
    from stage 79 (`held_of`), and assumes that the object keeps no decompressed content, that no symbol gives section 0 through the table for large section numbers
    and that the rows beside the object are those of `relas_for`.
  - `Sent`: Bald places apart or leaves out what the reference does not read as a part, and the scan of `.eh_frame` ends without an error.
  - `Closed` and the options of the link, as listed under [stream 10](#stream-10-rust-equivalence), and that a large file is scanned in ranges.

  `example_scans` meets all conditions of `file_scanned` with one file. No example meets those of `scan_complete_of`: `Understood` contains a whole run of the
  reference on a command and its files, which nobody has evaluated in the kernel.

**Stream 84, paused** since 2026-12-30 (session of stream 138). Everything that is proved is on `main`. `merged_of_calls` in [MergeStageCalls](../verification/aeneas/MergeStageCalls.lean) proves `Merged` from the calls of
`merge_names`, `dedup_named` and `finish_merge_dedup`, one after another, whether Bald compares the bytes of strings or their hashes. `merged_of_grouped_calls` does the same for
the route of giant links, with `scan` and `dedup_grouped` in place of `dedup_named`. [MergeCallsExample](../verification/aeneas/MergeCallsExample.lean) and
[MergeGroupedExample](../verification/aeneas/MergeGroupedExample.lean) meet all their assumptions with [an object](../verification/MergeStageExample.lean) of two equal constants, and the checker runs the calls.
What they assume besides:

- of the scans, that they cut each section into its strings or constants (`Scanned_`), and that a section that shares a table has the bytes, name and alignment of its representative.
  On the route of giant links the scan is proved. What it needs (`Grouped_`) follows from the same facts about the files as the parts below, if the inputs have less than 128 MiB together
  (`grouped_of_files` in [MergeStageGiant](../verification/aeneas/MergeStageGiant.lean)),
- of the parts of the reference, that they have the permissions of the output sections (`Shown`). That they are Bald's sections, with the same bytes and alignment, and one for each,
  follows from `parts_of_files` and `once_of_files` in [MergeStageInputs](../verification/aeneas/MergeStageInputs.lean), if `is_mergeable` accepted them (`Merges`),
  no relocation table names them, not even an empty one, and Bald expanded no compressed section of the file while parsing it (`SameFile.plain`),
- of the driver, that it places the merge inputs as listed and keeps the finished sections or makes them larger (`Collected`, `laid`),
- that no section is GNU MBIND,
- that no two strings of the link have the same hashes, if Bald compares those.

About [the functions themselves](aeneas.md#merged-strings-and-constants) it is proved which sections Bald merges, that a scan cuts one exactly into its strings or constants, that the sort by shard
keeps their order, that the shards of a name do not overlap, that two results either do not overlap or share a place
and have equal bytes, and that a relocation is given the place of the fragment it points into.

**Next**
- Prove `Scanned_` from the scans (begun on `claude/stream-138-scan`, whose catalog entry translates the scan as far as Aeneas goes. It waits for stream 157: a closure of another crate
  that adds with a check, as in `b34e05d171` on `claude/stream-138-reduced`): `scan_merge_sections_dispatch` in `bald-layout-bin-merge-scan` cuts each section, finds equal ones (`group_equal`) and counts the fragments.
  [MergeSplit](../verification/aeneas/MergeSplit.lean) to [MergeParallel](../verification/aeneas/MergeParallel.lean) and [MergeEqual](../verification/aeneas/MergeEqual.lean) have its parts.
- Prove `ReadHeaders` in [MergeStageFiles](../verification/aeneas/MergeStageFiles.lean) from the driver. `collect_merge_inputs` lists each section once that has the class for merging
  (`listed` in [CollectedInputs](../verification/aeneas/CollectedInputs.lean)), if the words of a file have different sections. `Walk::decide` gives this class only to a section
  of whole read-only entries that has no relocations (`decided` in [DecidedMerge](../verification/aeneas/DecidedMerge.lean)). What is left is the loop between them, `prepass_file`, which waits for stream
  157: Aeneas stops at two vectors of borrows of which one isn't returned, if the loop can also return early, and at a write through `&mut self` where `self` is an enum of two mutable slices
  (`ActiveBuffer::push`). What is also left is the step from `Accepts` to `Merges`: that both translations read the same file, that a section without relocations is named by
  no table, and what the parser checks (that the section lies in the file).
  That the headers are those of the sections is proved (`read_header_sound`).
- Tables that are left for later: only names that are not loaded have those (`RouteLeaves.ready`), and `Merged` is about loaded sections. Their rows (`expand_results` with the
  bases of the shards, in `deferred_tables`) matter for `.comment` and the debug sections.
- How the pieces lead there: `rests_of_names` in [MergeStageNames](../verification/aeneas/MergeStageNames.lean) proves `rests` for a whole link
  and both routes. For the ordinary route, `section_rests`, `hashed_row`, `exact_row` and `rested_of_section` lead there from
  `merge_shard_sound`, and `exact_named` and `hashed_named` in [MergeNamedRows](../verification/aeneas/MergeNamedRows.lean) give the rows
  of every table that `dedup_named` makes. `fit_of_named` in [MergeNamesFit](../verification/aeneas/MergeNamesFit.lean) derives what it needs of the names from the result of `merge_names`.
  `finish_ends` in [FinishWhole](../verification/aeneas/FinishWhole.lean) says what `finish_merge_dedup` leaves, and `names_of_whole` in
  [MergeStageFinish](../verification/aeneas/MergeStageFinish.lean) makes the `Names` of `rests_of_names` from it. `handed_of_deduped` in
  [MergeHanded](../verification/aeneas/MergeHanded.lean) derives its hypothesis `Handed`. What is left is `Ready`, the calls of the three functions one
  after another, and the pools of the finished layout.
- For `tables`, `tables_of_accepted` needs only that a row names a table of the list, and that the section has the flags of an accepted one. For
  `cut`, `cut_of_scan` in [MergeStageCut](../verification/aeneas/MergeStageCut.lean) leads from the scan of a section in Bald's file to
  the reference's part in its edited copy, if `is_mergeable` accepts the section and `stored` in `bald-input-types` reads it.
  Bald decompresses no loaded section unless
  it has SHF_COMPRESSED, so merged ones have no entry in `decompressed`. `kept_exact` in
  [SectionKept](../verification/aeneas/SectionKept.lean) proves the test for this. `loaded_kept` in [ContentsRefuse](../verification/aeneas/ContentsRefuse.lean) proves that `rewrite` makes no new contents for one. The serial loop of `parse_for_link` and its parallel path (`group_makes`) keep only what `rewrite` returns.
- Use [the parallel scan and the grouped route](aeneas.md#merged-strings-and-constants) in `Computed`. `rested_of_shelves` gives `rests_of_names` the rows
  of the grouped route, for any number of batches, and `shelves_of_routed` gets the shards for it from `dedup_in_batches` or from `scan` and `dedup`. What is left
  is in `prescan_grouped`, their caller. The part after `merge_names` is `dedup_grouped`: `dedup_grouped_sound` in [MergeGroupedNames](../verification/aeneas/MergeGroupedNames.lean)
  says what it returns, and `handed_of_grouped` in [MergeHanded](../verification/aeneas/MergeHanded.lean) that this is what `finish_merge_dedup` needs. It assumes that every
  alignment is below 2^32. The parser and `compressed_stream` refuse a larger one, but no theorem hands this on. That `prescan_grouped` calls the three functions one after another is read from the code.
- `finish_merge_dedup` returns (`finish_ends`), if its input is as `Ready` says. `Routes` follows from the results of both routes, but on the ordinary one
  not yet that an input and its representative have the same name. What `Ready` says about the placements is up to the callers.
- For the blocks of a linker script, `merge_grouped` in `bald-layout-script-merge` places the shards with the same `lay_shards` and `rebase` as the
  ordinary route, so `lay_shards_sound` and `rebase_ends` cover it. That it passes the shards on in order is read from the code.
- [These functions return](aeneas.md#merged-strings-and-constants), within limits that Bald checks, and all shards of a link return with one array
  of results (`every_shard_ends`, with `exact_fills` or `hashed_fills`). `named_returns` in [MergeNamedEnds](../verification/aeneas/MergeNamedEnds.lean)
  proves that `dedup_named` returns. The estimates of the scan only size its tables, so that they return for any estimate is assumed.
  `merge_names_returns` in [MergeNamesEnds](../verification/aeneas/MergeNamesEnds.lean) proves it for `merge_names`, if `read_header` returns, and `read_header_ends` that this does.

**Stream 90, now:** for [the common options](aeneas.md#command-lines-of-an-ordinary-elf-link), Bald and the
reference read the same inputs, directories, output and options from a line of any length, and open the same
files, also through library scripts such as glibc's `libm.a`. `CommandComplete.arguments_claim` proves this as `ArgumentsClaim` for the parser.
The stream is finished when Bald's own driver keeps `CommandClaim.Driver`, which the claims assume. `CommandComplete.settings_claim` says the same about the
options of all kinds of x86-64 output (`Settings.Claim`).

Two sessions shared the stream. Nobody works on `Opens` and `parse_options` now: what is left there is to remove the assumptions about the driver
that [stream 10](#stream-10-rust-equivalence) lists for command lines. **90b** has the other options of `LinkReferenceOptions`.

**Stream 140, paused on 2026-12-30:** `PatternClaim`, what version scripts and lists of names say about a name. One pattern is [proved](claim-stages.md#arguments) for GNU mode. Nothing
unfinished of this part is on a branch. What the link makes of the answer belongs to stream 131, and the tables of versions to stream 143. The steps from here, in this order:

1. The index over many patterns and the choice between nodes, in one new entry for `bald-version-script`, so that the proofs fit together. `classify_with`, `classify_versioned`, `DynamicList::matches` and
   the wildcards translate today, if `bald_symbol_pattern::set` (a table for speed) is opaque and `bald_version_wildcards`, `bald_symbol_pattern`, `bald_symbol_class` and the `get` of
   `bald_version_script_exact` are included. The `Symbol*` proofs would then be about this translation. The entry needs models for `BTreeSet` ranges, `HashMap` indexing, `Once` and the hash table of exact names.
   To prove: the wildcards answer "some pattern but a bare `*` matches", the index finds an exact name, and with these `classify_with` is `versionOf`. `VersionRuleProofs` and `VersionRuleJoin` already have the
   choice itself. The choice can be proved before the indexes, by assuming the two sentences about them.
2. `VersionScript::indexed`, which builds the indexes. Aeneas stops with "Could not match the contexts" at the closure in `order` that borrows. [Stream 157](#shared-parts) has it. It translates if
   all of `bald_symbol_pattern` is opaque, but then nothing links it to the proofs about one pattern.
3. Patterns that are not UTF-8 (`RawPattern::new::<false>`), then the readers of scripts and lists.

Not run on the tree that landed, and left to the final run of stream 133 on `main`: the mutants of `symbol-pattern`, `args` and the option entries, `check-relr-proof.sh --dynamic`, and the ELF entries
that only import the changed files of the Lean linker (`LinkReferenceDynamicVersionScript`, `LinkReferenceDynamicVersionPattern`, `SystemLinkScan`).

After that comes `CommandEnd.Ready` (below).

**Next**
- Remove what `Search` assumes about `bald-input` ([stream 10](#stream-10-rust-equivalence)). It reads files in parallel, so
  move its choice of files into pure functions.
- Cover the rest of the options. Of 459 names that Bald accepts for ELF in GNU mode on x86-64, 265 are proved.
  [A table](claim-stages.md#arguments) has the other 194, which are outside the claim, and says which of these matter. LLD mode is not covered.
  `--compress-debug-sections=zstd` is outside as well (`foreignSettings`), and `--defsym` with another symbol, which the static plan of the reference refuses. The reference refuses `-eh`,
  which GNU ld and Bald complete to `--eh-frame-hdr`. `system_link_options.py` (`dashes`) compares the linkers on this and on long names with one dash. Left is:
  - in `settle_front`, what it does with the diagnostics, and what reading a version script or a list of names does. Its
    loop is proved (`CommandSettle`). `-z undefs` and `--unresolved-symbols` do not need it: `words::read` stores them.

  `bald_args_tables` has the tables. The first word that `bald_args_plain::words` does not know sends the rest of the line to
  handlers without proofs, so an option that leaves `unshared` needs a row there.
- The order for what is left of 90b, agreed on 2026-12-25:
  1. `-z common-page-size=N`, where GNU ld and Bald place sections by the size and the reference ignores it, so the layout streams have to say what
     the claim should be;
  2. `-z noseparate-code` with the owner of that behaviour in the Lean linker;
  3. `-T`, only as far as reading the command goes, because the layout proofs don't cover scripts yet.

  Both programs read `--package-metadata`, `--sort-section`, `--copy-dt-needed-entries`, `-n`, `-N`, `-Ttext`, `-Tdata` and `-Tbss` alike, but the claims still leave them
  out. The reference adds an input with the note of a package, while Bald writes the note itself. `--copy-dt-needed-entries` adds libraries. The proofs about the order of sections are about the usual one, without `--sort-section`. For the others the
  reference places the sections with a script. The stages after reading would need a word about each.

  Before a name comes into the claim, check that streams 83, 85, 86 and 124 don't assume that it is absent. If one does, tell that stream, and the name
  stays outside.
- Options that Bald accepts and the reference refuses, found by the random layouts of stream 125: `-z rodynamic`, `-z nosectionheader`, and
  `--image-base=` for PIEs and shared libraries. No surveyed link has the first two.
- `CommandEnd.end_agrees` follows the options into `LinkArgs`, for a command without a script. The crate `bald-args-finish` has the steps after the
  words in their order, and is translated. What they need from files, for messages, for scripts and for other formats is behind the trait `Rest`,
  about which the theorem assumes nothing. It starts at a state with the options of the words (`CommandEnd.Ready`). Two pieces of code before that
  aren't translated: `settle_front`, which calls the proved `CommandSettle.settled`, and the part of `parse_with_diagnostics_inner` between the
  parser and `finish_parse`, which chooses the emulation, reads order files and prints versions. Move them into the crate in the same way.
  Aeneas repeats the rest of a function after each branch, so each function there has few of them.
- `CommandWitness` has a command, with its files, that meets all hypotheses of `CommandAsked.options_claim`, and `CommandDriver` shows that the
  assumptions about the driver (`CommandClaim.Driver`) can hold. `CommandExample` runs the parser and `finish` on real commands. Prove them about Bald: its search for libraries, and two steps for library scripts,
  to look in one more directory and to open the file of an INCLUDE (`CommandFiles.Scripts`). `ScriptReader` has the rest of the reader.

### Options that the reference refuses

Bald accepts 113 option names for ELF in GNU mode that the reference refuses. This list proposes which of them a drop-in
reference should support, the most useful first. [Stream 117](#stream-117-common-options-that-the-reference-refuses)
has added the most common ones. These are not decided or started. A search for the
long names in the specs of GCC 13 and the text of Clang 18, rustc 1.100, CMake 3.28 and libtool found only `EB`, `Ur`, `dc`,
`debug`, `dll`, `export`, `fuse-ld`, `help`, `help-all`, `help-hidden`, `out-implib`, `pic-veneer`, `print-sysroot`,
`reproduce`, `target-help` and `trace`, some of them certainly for other programs. The order and the users below are
therefore a judgement about projects' own flags and distributions, not a count.

| Options | Who uses them | Stage it touches |
| --- | --- | --- |
| `--reproduce`, `--time-trace`, `--why-live`, `--dependent-libraries` | Users of LLD | Reports only, except the last |

The other names are for other machines (Arm, PowerPC), for LTO with LLVM, for Android, or only Bald and LLD have them.

### Open parts of stream 85

The stream is not finished. [AddressedStage](../verification/aeneas/AddressedStage.lean) derives `BaldStage.Addressed` from the results of this stream,
but nothing gives its hypotheses for a whole link of the shipped code. They are the open parts below.
Two sessions share what is left:

- **85a, layout:** glue, order, other layouts, the other fields, and the
  layout facts that [the header proof assumes](#stream-10-rust-equivalence). `RelroPlace` proves those about the start of
  PT_GNU_RELRO, but it assumes `Ahead`: protected sections come before other writable ones. `RelroOrder` derives that from the
  key by which Bald sorts, and `RankFits` proves that each section's rank fits its protection. `OrderNotes.ahead`
  derives `Ahead` for the order after the notes move. [StageOrderInputs](../verification/aeneas/StageOrderInputs.lean)
  now derives `DefaultOrder.Inputs` and readiness from bin keys, alignment, part placement and header facts.
  [BinRows.orderBins](../verification/aeneas/BinOrderKeys.lean) supplies key uniqueness and powers of two for GNU bins.
  Still show that both stages use the same rows and later additions preserve the keys and powers.
  Discharge the size, permissions, lazy slot and unwind conditions for ordinary links.
- **85b, symbol values:** definitions and the thread-local block, so `resolve_general` first.
  [LldEdges.edges](../verification/LinkReferenceLldEdges.lean) bounds the four non-header image symbols for ordinary x86-64
  LLD layouts with stored RX code. [ImageNames.lld_edges](../verification/aeneas/ImageNames.lean) adds the header condition.
  Empty descriptions can advance the cursor, and trailing alignment can leave `etext` and `_end` inside their LOADs.
  Without `.bss`, initialized writable data can coexist with a zero `__bss_start`, violating `Named.Divides`.
  Prove the driver's retained image, lookups, `end_at_bss` and delivery of the values under the placement and order assumptions.

These parts have no proof about Rust yet:

- **Glue.** `OrdinaryStage.placed` covers the order and the address stage of an ordinary link, and `NoteStage` composes the
  calls for PT_NOTE. `OrdinaryOptions` proves for which sections and page sizes a link gets these paths, and `OrdinaryStage.ready` what its
  options then satisfy. [OrdinaryRoute](../verification/aeneas/OrdinaryRoute.lean) proves which options lead a link to
  the address stage (`Plain`), what it learns of them (`link`), and that its addresses arrive in `AssignedAddresses`.
  [OrdinaryOrder](../verification/aeneas/OrdinaryOrder.lean) does the same for the whole of `order_sections` and its rank rules. `assign_addresses` first calls `ordinary::route`
  and returns what it gives (`link_route`). Only this one call is not translated, as Charon needs more than 8 GB for the whole function.
  [SegmentNumbers](../verification/aeneas/SegmentNumbers.lean) covers the new numbers that segments and notes get when empty sections leave the order.
  [Addressed](../verification/aeneas/Addressed.lean) proves that nothing changes sections and segments between the address stage and that step.
  [FinishPages](../verification/aeneas/FinishPages.lean) proves which page the headers state, and when that raises the alignment of segments.
  [LayoutHanded](../verification/aeneas/LayoutHanded.lean) joins these three, and gives the assumptions of `LayoutOrdinary.claimed` about segments, the page,
  the room for the headers and the groups of notes.
  The drivers around them, `bald-layout-assign`, `bald-layout-assign-sections` and `bald-layout-assign-finish`, are not translated. They have to carry the
  results of the proved functions into the finished `Layout` unchanged. [LayoutFinished](../verification/aeneas/LayoutFinished.lean) lists these values
  (`Carried`) and proves `LayoutOrdinary.Passed` from them. Open are its other assumptions (`Fits`): limits of addresses and counts from what
  `OrdinaryStage.placed` proves, the number of headers from `HeaderCount`, and the sections of the special headers. An example that meets all of them is missing too,
  and a proof that the size of RELRO is zero whenever `has_relro` finds nothing to protect, as `prepare` then stores zero.
- **Where LOADs end.** A LOAD can end later than its contents: at the end of the page if RELRO protects all writable data, and at the alignment
  of a section without contents. Bald then gives `_end` and `etext` the end of the contents, as GNU ld does. `Named.Serves` asked for the end of the
  LOAD, which was false for such links. It now asks that all contents end before the name, and the name not after the LOAD (`Past`). 1200 links with
  random sections, some of them empty and aligned, met this. LLD puts `_end` at the end of the LOAD.
  A program whose only data is `.init_array` is such a link. `Split` covers it: both names follow the stored data and RELRO.
- **`_edata` and `__bss_start`.** GNU ld and Bald store a zero-filled `.data.x` in `.data`, so it lies before both names, and so does zero-filled
  RELRO. If an input has bytes for `.bss`, these lie after `__bss_start`. `Named.Divides` did not allow any of this. It now asks what a program
  needs that clears its memory from there to `_end`. Bald put `.data1` and `foo` after such a `.bss`, so a program would have cleared them. In GNU mode
  it now puts them before `.bss`, like GNU ld (`stored_bss`). `EdgeStage.Cuts` covers all these links. `EdgeParts.sits` assumes that in GNU mode an
  output section is `.bss` exactly if its inputs belong there by name (`called`, stage 83).
- **Order.** `DefaultOrder` covers the whole order of an ordinary link, and its `usable` gives what `DefaultStage.Ready` asks of
  it. Open are its assumptions about the sections (`Inputs`), which stages 83 and 84 make. At most one section has the rank of `.got.plt`
  (`OrdinaryStage.Ready.alone`), because only `.got.plt` and writable `.plt` and `.iplt` can have it (`RankFits.slot_names`). That assumes that
  the merge joins sections of one name and that `.plt` and `.iplt` are code (stage 83). A zero-filled `.plt.got` or `.plt.sec` really breaks `front`.
- **Other layouts.** The general loop: scripts, chosen addresses, `-z noseparate-code`, a writable
  first LOAD, and large-model data after `.bss`.
- **Read-only data in an executable LOAD.** `Carries` and the reference (`h.flags = partPermissions p`) ask each LOAD for
  exactly the permissions of its sections. With `--no-rosegment` (LLD) or `-z noseparate-code` (GNU), Bald puts
  read-only data in an `R E` LOAD. The reference accepts both options without effect, so the claim is false for them.
  Let the reference refuse the options, or let its LOADs have more permissions. Its reader of unwind sections
  (`Stream.readonly`) also asks for flags of exactly 4.
  Until the reference does it too, `unshared` keeps `-z noseparate-code` out of the claim. When it does, remove that
  exclusion. `--no-rosegment` changes nothing in GNU mode without `-z noseparate-code`, so the claim keeps it.
  A fix is on branch `claude/stream-156-shared-code` (from stream 156, not on `main`, so the claim is still false for these links). There a LOAD can also hold read-only data, unwind
  data and notes if the last of these options in the command asks for it (`Job.sharesCode`, `roles`), and the exclusion is gone. `link_reference_shared_code.py` passes with GNU ld, LLD and Bald, also on
  damaged files. The modules of the reference compiled, except after the last change to `LinkPicRuntimeAudit`, which is for static PIEs. Those are still refused, and `LinkPicAuditPie` needs the same change.
  In the proofs about Bald, `output-apply-types` passed, and the modules up to `FrameClaims` compiled. Open are `FrameShipped`, `FrameJoined`, `AddressedStage` and `PlacedWitness`, which are edited but not compiled.
  Then rebase it, and run all proofs that `changed-proofs.py` lists.
- **Unwind sections.** `LayoutStage.framed` derives `Addressed.framed`, but assumes that `.eh_frame` and `.eh_frame_hdr` are
  read-only sections with bytes in the file and memory, and that PT_GNU_EH_FRAME names the whole index.
- **Definitions.** `GlobalValues` proves which value `resolve_general` gives each kind of definition:
  COMMON symbols keep the address of their block, a weak name without a definition is zero, and a
  linker-defined name gets the result of `linker_value`. The functions that it calls stay arbitrary.
  [GlobalStage](../verification/aeneas/GlobalStage.lean) derives `missing` from it, and the field `values` for
  names, under [assumptions about symbol values](#stream-10-rust-equivalence). [ImageNames](../verification/aeneas/ImageNames.lean) proves which edge
  of the image names such as `_end` stand for, and that the reference accepts these values if the edges are right (`Edges`).
  [EdgeStage](../verification/aeneas/EdgeStage.lean) derives `Edges` for an ordinary GNU mode image, with or without data, under
  [assumptions about symbol values](#stream-10-rust-equivalence).
  `LocalStage` does so for local symbols, one at a time. [NamedBounds](../verification/aeneas/NamedBounds.lean)
  proves which ends of a section names such as `__start_x` and `__init_array_start` stand for, and that these serve the reference
  (`Named.Spans`) if the section holds its inputs in a row and nothing else (`Follows`, from `RowFollows` of stage 83). GNU ld splits inputs
  of one name by type, and the names then bound the output section of the first input (`Named.leading`). LLD has one section, so
  the reference accepts both. `RowFollows.row_leads` derives from `Rows.meets` that a section holds exactly these inputs in GNU mode,
  and `c_name` that a name in C is the output section of the inputs called so, except `LARGE_COMMON`, which GNU ld puts into `.lbss`.
  Left: those assumptions, `Edges` in LLD mode, and the same for `__init_array_start` and the like: an input called `.init_array.x`
  is in the output section, but not in the list of the reference.
- **The thread-local block.** `TlsStage.template` derives `template` from `tls_layout_in` and the places
  of the thread-local parts, under [assumptions about the layout](#stream-10-rust-equivalence). `template` asks for `Tls.Audit.Serves`, not for the smallest block (`Valid`):
  GNU ld and Bald keep a thread-local section that only a note refers to, and the reference does not.
  `link_reference_tls.py` tests both cases with real links.
- **The entry.** `GlobalStage.entry` derives the field `entry` from the value of the entry's global, under
  [assumptions about symbol values](#stream-10-rust-equivalence).
- **Records in the order of what they describe.** `LinkedOrder` (no example yet) derives `linked` from `Packed`, and [LinkedRows](../verification/aeneas/LinkedRows.lean)
  derives `Packed` from the three functions that `apply_link_order` in `bald-layout-bin-ordering` calls for each output section: `sort_linked`
  ([LinkedSort](../verification/aeneas/LinkedSort.lean)), `offsets::assign` and `store`. Open: that `apply_link_order` gives them the right rows
  (`Rows`, `rooms`) and stores what they return. Records that describe several output sections go by address, as with GNU ld
  (`Place::key`, `climbs_addressed`). Bald went by output section first, which is wrong where sections share addresses: `.tbss` and sections
  that are not loaded. For such records `bald-layout-assign-link-order` repeats the layout until no record moves. Open: that the addresses it
  sorted by are those of the layout it returns. All others describe one output section (`climbs_alone`).
- **How far the addresses go.** `OrdinaryStage.placed` puts the sections and LOADs between the base and the end of all memory (`Held`), and bounds
  that end by the base, the headers, 20 page pairs, the sizes and alignments of the output sections and what a lazy GOT needs.
  `LoadBody.spent` counts what each section can add, [LoadCosts](../verification/aeneas/LoadCosts.lean) adds it up (RELRO ends once, one
  section is padded), and [SortLevels](../verification/aeneas/SortLevels.lean) and `LoadGroups.Loads.few` show that there are at most 20 LOADs.
  `.tbss` has a cursor of its own and can pass the end of memory by its size and alignment (`LoadCosts.hung`).
  [WindowStage](../verification/aeneas/WindowStage.lean) derives the window of the field `compact` from this, with the thread-local block
  (`window`), and that it is no larger than `room` (`sparing`). `room` was too small twice. It allowed for each alignment twice, but two
  `.tbss` parts of one byte, the second aligned to 4 MiB, take 12 MiB with GNU ld and got 9 MiB. And it counted only the reference's parts.
  An empty `.data` aligned to 2 GiB moves the output section with GNU ld and Bald, which then refuse `mov $x,%rdi` (R_X86_64_32S), but the
  reference drops the section and links. So `room` now counts all loaded sections of the selected files (`carried`), also for those
  that GNU ld's script keeps and the reference drops.
  `sums` derives the bounds on sizes and alignments that `sparing` needs, if each output section is no larger than its packed parts and
  what Bald adds ([`Fills`](../verification/aeneas/PackedSums.lean)). [BinFills](../verification/aeneas/BinFills.lean) derives `Fills` for the
  sections of the binners, in any order of their inputs (`fills`), and that no two of them hold one input (`once`). Open: `Fills` after the
  steps that append to these sections (COMMON symbols, merged entries), that each part is a section of a selected file or a part of the
  reference (`known`), and that the tables are small (`tables`). The reference takes neither
  IFUNCs nor GOT relocations that survive relaxation, so there is no PLT or GOT that grows with the inputs.
- **Where the file ends.** `OrdinaryStage.placed` gives the field `extent` of `Addressed` if each LOAD starts on a file page of its own, which is Bald's
  default for x86-64. `-z separate-code` and a larger `-z max-page-size` pack the file. Then `extent` has no proof for LOADs without file bytes.
- **Fields of `Addressed` without a theorem.** `placed`.

**Stream 88 is finished.** [FrameClaims](../verification/aeneas/FrameClaims.lean) proves `UnwindClaim` from `Supplied`, the
[assumptions about unwind records](#stream-10-rust-equivalence). `sound` joins [FrameIndexed](../verification/aeneas/FrameIndexed.lean)
(the reference finds one correct entry for each function), [FrameLoaded](../verification/aeneas/FrameLoaded.lean) (loads
hold both sections, and the distances reach) and [FrameTouches](../verification/aeneas/FrameTouches.lean) (its part of
`Faithful.apart`). [FrameCovers](../verification/aeneas/FrameCovers.lean) proves `covers`. The assumptions list the lemmas about
the steps of the collector and the writer. Anyone who wants to remove an assumption can start from them. Bald only rewrites
absolute encodings (`bald-eh-frame-rewrite`) in position-independent output, so static links don't need that crate, or
`bald-eh-frame-plan` beyond `Tracker`, which only GNU mode uses.

What Aeneas says about the functions behind these assumptions, with the pin `3f1ae8db` on 2026-12-24. `--try` needs
`--include` for `bald_eh_frame_runs::_`, `bald_eh_frame_read::_` and `bald_eh_frame_rewrite::Record`:

- `retain_live_cies` translates, and `FrameRetained.retained` proves it.
- `collect_serial` translates since its key is a type parameter, and `FrameGather.collected` proves it. So does
  `collect_parallel`, which links with many records use, and `FrameParallel.gathered` proves it.
- `walk::records` translates, and `FrameParsed.records_exact` proves it. It asks for symbols and relocations through the
  trait `walk::Input`. `step` returns plain numbers, because a record that borrows from the reader made every join in the
  loop fail.
- `parse_section` translates with the `Source` that it gives the walk, and `FrameSection.parse_exact` proves it. The
  observer of the walk holds only what it changes and gets the rest through a shared borrow: Aeneas cannot give back a
  `&mut` of a struct that also holds the placements. `ObjectFile::section_name` uses a raw pointer, so `section_bytes` and
  `relas_for` stay foreign.
- `collect_with_policy` translates, and `FrameWholeLink.whole_link` proves it. Its
  loop over the parsed sections (`gather`) and the facts about the output section (`describe`) are their own functions,
  because Aeneas cannot join branches in a closure that hold borrowed results. `whole_section` crashes Aeneas
  ("ty_regions shouldn't be called on erased or body regions"). GNU ld alone reaches it, for a section that it cannot parse.
- `write_run` translates, and `FrameWriteRun.placed_exact` proves it. Its cold paths return plain values from free functions,
  since Aeneas cannot join borrows, and this also keeps the hot loop's values in registers.
- `write_eh_frame` translates since its steps are functions of their own. `write_records` splits the section among threads, and
  `FrameThreadPlaces.threads_exact` proves it. `FrameSections.placed` proves the rest, and `FrameStored.stored` joins both with the claim.
  The checker models the pointer in `ImageMut` as the bytes behind it. PLT records, a wide table and incremental links have no theorem.
- `sort_by_position`: mixed groups of types and traits.

### Parts of an incremental link

91 and 92 are about Bald's own checks and cache, so they do not wait for 79 to 90. Each has a Lean
statement that [stream 11](#stream-11-incremental-equivalence) can use. For 91 it is
[what is known when a patch is tried](link-cache.md#when-a-patch-may-be-tried). For 92 it is
[what a link gets from a cache](cache-wire.md#what-a-link-gets-from-a-cache), proved about the shipped
writer and reader.

93 to 95 need not wait either. They compare a patch with Bald's own full link at the same layout, so they can
assume what the full link does as a short list of facts and leave their proofs to 79 to 90. All three share
one statement of these facts, which 93 owns. State them for
any ELF output where the code is shared, not only for freestanding static programs
([why](#stream-118-the-claim-for-every-elf-output)).

| Stream | Claim | Start with |
| --- | --- | --- |
| 91 | A patch is only tried when the old file, cache, command and inputs allow it | `RelinkAllowed` [states it](link-cache.md#when-a-patch-may-be-tried). **Finished.** Proved about the shipped Rust: if `prove_inputs` succeeds, `Allowed` holds, for an unchanged command, for new names of inputs and for codegen units that come and go. An object is only laid out again if the options and the names allow it (`prepare`). [What this assumes and what is left out](link-cache.md#when-a-patch-may-be-tried) is that independent `.rlib`s can swap places, the reading of files, the parallel loops, and one call that Aeneas doesn't translate yet (`cached_replace_relink`) |
| 92 | The cache reads back as it was written, and a damaged or stale one is refused | **Finished.** [What a link gets from a cache](cache-wire.md#what-a-link-gets-from-a-cache): the store makes an `Image` (`ImageWritten.written`), which opens whole (`written_opens`). Any other bytes are refused or give the same values, unless a checksum of 32 bits fits by chance (`opened`, `damaged`). Assumed are that threads fill separate parts of the file, the memory map and `bytemuck`. [Still on trust](cache-wire.md#what-a-link-gets-from-a-cache): `try_persist`, which chooses what is written, and `write_placement`, which gives the patch blob of an unchanged archive member its new places |
| 93 | Edits that keep the layout give the bytes of a full link at that layout | [Stated for every kind of output, and proved for the operations that a patch runs](link-cache.md#what-a-patch-in-place-leaves). `patched`, `operations_exact` and `inspect_sound` hold for every kind of output, both modes and all targets, if `Fills` holds for the filler. That is proved for x86-64 in GNU mode only. [What `validate_patch_plan` accepts](link-cache.md#what-the-check-of-a-plan-accepts) is proved for the whole function (`plan_sound`). If the plan fits the new link, an accepted patch leaves the file of a full link (`patch_exact`), but for plans that also repair code. [What `build_patch_file` plans](link-cache.md#what-a-plan-holds) is proved for the whole function (`build_sound`), and that an accepted patch with these plans [leaves the file of a full link](link-cache.md#from-a-plan-to-the-file-of-a-full-link) (`patch_leaves_full_link`), under the assumptions listed there. This holds for the first patch after a full link. For later ones, [the record that a patch leaves](link-cache.md#what-a-patch-in-place-leaves) has to be that of a full link: proved so far are what a plan writes into it, and that the reader of the cache finds that. Next: join the two halves, examples for their assumptions, and that a full link records the same; then sections with deletions |
| 94 | Moved and added sections get free room, and every table that names them follows | [Stated for every kind of output and tested](link-cache.md#what-a-patch-leaves-that-moves-or-adds-sections) (`replaced`). Proved: no two claims share a byte (`claimed_free`), and the loop over the sections of an object (`place_all`) makes only such claims. In the symbol table, exactly the rows of moved definitions go, the others stay in order, and each row names its section. In a new `.dynsym`, relocations keep their symbols, also if all of `.rela.dyn` is written again, symbols keep their versions, `.gnu.version_r` requires what they need, and `.gnu.hash` finds every export. The patch's segments are above the image. A function that moves leaves a jump for each of its names, or the name is reported. In `.dynamic`, the entries whose tags the patch names have the new values, and nothing else changes. Storing the writes on every core gives the bytes of all writes in order. What it puts at addresses is written at their places. [FreedWrites](../verification/aeneas/FreedWrites.lean) covers surviving fills and disjoint raw copies under the [file and padding premises](link-cache.md#what-a-patch-leaves-that-moves-or-adds-sections). [kept_follows](../verification/aeneas/MovedSymbolRowsKeep.lean) connects retained non-TLS rows to the layout under the span and global key contracts. Derive those contracts and the row reads from production. TLS, FILE, SECTION, definitions outside the rewritten range, relocations, slots, stubs, jumps and planner correspondence remain open. |
| 95 | Changed definitions and live sections reach every object that needs repair | [Stated for every kind of output](link-cache.md#what-a-patch-does-when-names-change), and `right` and `dropped` are proved from what a patch checks. Fifty-two faults are fixed, most of them found by random edits, eight by the proofs about `Covers` and edits with `--icf`, and three by [long runs of patches](../verification/changed_long.py), and [the histories of five projects](elf-relink-histories.md#a-check-before-a-push) show that ordinary edits are still patched. Proved about the Rust: `Reach::holds`, `Reach::holds_rescued`, how they read the record, the search for a lost chain, and which of several files comes first. [FirstCopy](../verification/FirstCopy.lean) proves that a program has the copy of an inline function that a full link keeps, or an equal one, from a list of what Bald does. [ListedCallers](../verification/aeneas/ListedCallers.lean) proves that what the search for a lost chain is told covers all that a full link sees, from facts about what Bald notes. [SettledObjects](../verification/aeneas/SettledObjects.lean) proves the loop that works out which sections of the changed objects a full link keeps, and [SettledUses](../verification/aeneas/SettledUses.lean) gets one of those facts from it. The address and jump proofs below address [wrong calls](link-cache.md#the-wrong-call-of-110) |

Stream 95 also has an [address proof](../verification/PresentDefinitions.lean) for already placed sections.
`definitions_sound` accounts for named jumps and incoming claims. Without a jump, `direct` requires the global
to equal the section base plus the symbol value. The model is compared with `definitions_of` on 100 inputs.
[PresentDefinitionImages](../verification/PresentDefinitionImages.lean) traces ordinary globals to decoded rows under
the cache and placement premises. [recorded_and_kept](../verification/PresentDefinitionJumps.lean) relates an indirect
definition to a movement in the ledger and a retained jump. The [replay](../verification/PresentDefinitionImages.py)
checks weak and strong winners and a moved function. Prove Rust correspondence, decoding, placement, supplemental
lookups, `Facts::of` and publication by `names`.

## Streams 96 to 106: Lean proofs of production Rust

These streams finished retiring the bounded harnesses in their crates.
The [Aeneas guide](aeneas.md#proving-linker-properties-in-lean) explains
how to run the proofs over extracted Rust. The [property inventory](proof-roadmap.md)
tracks coverage separately, including partial claims and open work.

| Stream | Part | Catalog | Crates, without `bald-` |
| --- | --- | --- | --- |
| 96 | **Finished.** Input reading, caches, memory and writes | `elf` | |
| 97 | **Finished.** [Command-line state and shared options](aeneas.md#small-crates-from-one-catalog) | `args` | `args-build-elf`, `args-build-id`, `args-common`, `args-diagnostics`, `args-last-wins`, `args-output-mode`, `args-parser`, `args-script-command`, `args-spelling`, `args-state`, `args-values` |
| 98 | **Finished.** [Option tables, response files and native commands](aeneas.md#option-tables-and-response-files) | `args` | `args-native`, `driver-options`, `native-argv`, `relink-args`, `response-bytes` |
| 99 | **Finished.** [ELF and Mach-O option parsing](aeneas.md#small-crates-from-one-catalog) | `args` | `args-macho`, `args-parse-a`, `args-parse-b`, `args-parse-macho`, `lld-lto-options`, `macho-driver-ld64` |
| 100 | PE option parsing | `args` | Finished |
| 101 | **Finished.** [PE, PDB and CodeView](aeneas.md#small-crates-from-one-catalog) | `pe` | `codeview-reindex`, `pdb-msf`, `pdb-msf-write`, `pe-incr-gaps`, `pe-incr-ordered-state`, `pe-write-headers` and others |
| 102 | **Finished.** [Mach-O and WebAssembly](aeneas.md#small-crates-from-one-catalog) | `macho` or `wasm` | `macho-commands`, `macho-dylib-plan`, `macho-fat`, `macho-incr-chain-pages`, `macho-linkedit`, `macho-patch-saved`, `wasm-compress` and others |
| 103 | ELF patches: relocations and unwind records | `relink` | Finished |
| 104 | **Finished.** [ELF patches: symbols, imports and tables](aeneas.md#small-crates-from-one-catalog) | `relink` | `elf-incr-endbr`, `elf-replace-arch`, `elf-replace-elf`, `elf-replace-first`, `elf-replace-imports-kept`, `elf-replace-index`, `elf-replace-population`, `elf-replace-resolve`, `elf-replace-symtab` |
| 105 | **Finished.** [ELF layout, scripts and dynamic tables](aeneas.md#small-crates-from-one-catalog) | `elf` | `dynamic` (once `dso-gnu-hash`), `dso-selection-policy`, `elf-map`, `elf-stack-policy`, `gc-edges`, `gc-unwind`, `icf-refine`, `input-elf32`, `layout-assign-symbols`, `layout-bin-chunks`, `layout-bin-hinted`, `layout-bin-sframe`, `layout-dyn-gnu-order`, `layout-dyn-strings`, `script-dot-offset`, `script-number` |
| 106 | **Finished.** [ELF relocations and unwind records](aeneas.md#small-crates-from-one-catalog) | `elf` | `aarch64-errata`, `android-relocs`, `arm-be8`, `arm-exidx`, `binary-write`, `eh-frame-read`, `eh-frame-rewrite`, `output-apply-i386`, `output-apply-x86-64`, `output-patch` |

For new properties, use the appropriate `--format` catalog and the
reference linker's definition where available. Keep the original fault as
a mutation. Aeneas ignores destructors and cannot follow raw pointers.
Extract the logic that can be proved and test the remaining effects natively.

## Stream 107: merging and CI

Own the merges of streams 10, 11 and 75 to 106, and the proof jobs of
`aeneas.yml` and `lean-proofs.yml`. Write no proofs beyond repairs.

- Those streams push to their own branches, with `Stream: N` at the end of each commit
  message, or to `proofs`. Find the branches as
  [stream 13](#stream-13-integration) does. Merge several finished ones at a time, run the
  affected proof suites on the result, then push it to `proofs`.
- **Roll `proofs` up into `main`** whenever it has something new and the last roll-up is done, several times an hour if it can be.
  This comes before your other work:
  1. Merge `origin/main` into `proofs`. Resolve conflicts, asking the stream if the right result isn't clear.
  2. On the merged tree, run `scripts/check-before-commit.sh --quick`, compile the plain Lean modules
     (`scripts/check-reference-modules.py`, a minute after small changes), build Bald, and run the tests of the crates that
     either side changed. The slow proof suites don't hold up a roll-up: each stream has run its own, and a change from
     `main` that breaks a proof has already broken it there.
  3. Push the merge to `proofs`, then the same commit to `main`. Both are fast-forwards. If either has moved, merge what is new and
     repeat step 2 for what it touches. If `main` brought only crates that `proofs` did not change, push once the merge
     compiles, and run their tests after that.
  4. Keep the suites that `scripts/changed-proofs.py` names running beside this, on the newest merge, for everything merged since they
     last passed. Repair what an outside change broke on `proofs`. Send a stream's own fault back to it, and revert its commits if it
     can't fix them within about an hour.

  `scripts/roll-up.py` does steps 1 to 3. Name a test that already fails on `main` with `--allow`.
  If a stream's commit fails step 2, revert it on `proofs`, tell the stream, and roll up the rest.
- Merge on local results, and never hold up a merge for CI.
- Get every proof job passing on `main` and keep it so. Pushes to `main` don't start the
  workflows. They run nightly. In between, keep at most one run of each going on `main`, covering
  everything merged since the last. When it ends, repair what failed and start the next
  (`gh api -X POST repos/kevinheavey/bald/actions/workflows/aeneas.yml/dispatches -f ref=main`),
  and find the commit behind a failure. An `aeneas.yml` run replaces one still waiting on `main`.
- Return a broken branch to its stream with the error. Repair a proof on `main` yourself if a
  change to Bald broke it.
- Split a job before it nears its time limit. For a catalog of crates, add
  [shards](aeneas.md#crates-against-the-reference-linkers) to the matrix.

**Done when** the streams it merges are finished.

## Stream 108: the older dynamic linker

Split from [stream 1](#stream-1-one-linker). Own `LinkReferenceDynamic*` and the `--compare` audits.

**Finished.** The older dynamic linker is gone: its command, `Job` (its description of a link), the profiles, the made-up
startup code for glibc and the options that only it had. [`LinkReferenceCompare`](system-link.md#comparing-other-linkers) and the other
commands of the one linker do what its audits did, and [its tests](link-dynamic.md) use them.

[`SystemLinkMemoryProofs`](../verification/SystemLinkMemoryProofs.lean) says what a planned
image and the files compared with it [hold in memory](system-link.md#in-memory). It covers pointers, GOT words,
PLT calls on x86-64, late binding, RELRO, constant data and thread-local GOT entries.
The interpreter of `Chain*` and its theorems hold for any program with a `Program` instance, and
[`SystemLinkRun`](../verification/SystemLinkRun.lean) gives one for planned images. `CompareCode*` and `Exit*`
work the same way, with `Caller` instances.
[`SystemLinkScope`](../verification/SystemLinkScope.lean) has the symbol search, and
[`SystemLinkNames`](../verification/SystemLinkNames.lean) has the results of `Version*`, `Visibility*` and `Symbolic*`.
[`SystemLinkHost`](../verification/SystemLinkHost.lean) and [`SystemLinkResolver`](../verification/SystemLinkResolver.lean) have those of `Host*` and `Resolver*`.
[`SystemLinkCopy`](../verification/SystemLinkCopy.lean) has those of `Copy*`, and [`SystemLinkDirectory`](../verification/SystemLinkDirectory.lean)
those of `Path*`, `Hash*`, `Weak*` and most of `Array*` and `Relr*`.
The audits of incremental links use [one policy](link-dynamic-history.md), which links each recorded command as planned.
Bald's loop over the libraries is executed by [`dyn_proof.py`](../verification/dyn_proof.py), and `Choosing.executed` covers it for planned links.

What is left in `LinkReferenceDynamic*` is what planned links use, and theorems that never mentioned `Job`. Some of those are
about functions that only the older command called, such as `Archives.indexed`, `GcTables.*` and `checkedABI`, which keeps
the list of known glibc functions. They stay because nothing
replaces them word for word.

**Where the new linker differs.** `ImportProofs.importedAddress` has no replacement. It was about a rewrite that the linker does not make:
the older command turned `lea` of an imported name into a load from the GOT. A planned program copies the variable or takes the
address of a PLT entry instead, like the other linkers. The lemmas `dynamicDisplacements_eq`, `Image.layout_eq` and `requests_eq` only gave
the compiler faster versions of deleted functions.

The moved tests also found differences from GNU ld and LLD, which are [stream 114](#stream-114-dynamic-links-like-gnu-ld-and-lld).

This is what replaces each theorem of the older linker. The old names are in `LinkReference.Dynamic`, the new ones in `SystemLink`.
`Directory`, `Names`, `Ran`, `Opened` and so on are what the commands of
[`SystemLinkRunMain`](system-link.md#in-memory) check.

| Old theorem | New theorem |
| --- | --- |
| `linked` | `link_sound` |
| `loaded`, `pointer`, `localPointer`, `absoluteRequest` | `pointer_loaded` |
| `localLoaded`, `directAfter` | `field_loaded` |
| `untouched`, `Batch.loadedInput` | `section_loaded`, `data_loaded` |
| `Batch.loadedZero` | `zero_loaded` |
| `required`, `publishedRequirement` | `Facts.import_version`, `Names.import_version` |
| `searchable`, `HashStyle.published` | `Directory.lookup` |
| `searchPath`, `Path.directories` | `Directory.directories` |
| `gotRequest`, `gotAccess`, `fixedAccess` | `field_loaded`, `slot_loaded` |
| `requestAt`, `dispatchAt`, `bindingAt`, `bindingInGroup` | `call_loaded`, `call_goes`, `first_call` |
| `Callbacks.callbacks` | `Directory.callbacks` |
| `Callbacks.localCallback`, `symbolicCallback`, `everyCallback` | `Directory.function_loaded` |
| `Protection.physical`, `slot`, `stable` | `Facts.relro`, `Facts.sealed`, `relro_stable` |
| `relativePartition`, `packedStream`, `packedWord`, `packedCapability` | `Image.packed_or_plain`, `Directory.packed`, `pointer_loaded`, `Directory.capable` |
| `importVersion`, `exportVersion` | the same in `Names` and `Facts`, as `import_version` and `export_version` |
| `versionMap`, `hiddenGlobal` | `Names.versions`, `Names.hidden_global` |
| `exportBinding`, `protectedBinding` | `Names.export_binding`, `Names.protected_binding` |
| `LocalBinding.publicLocal`, `samePriority`, `selfFirst` | `Names.public_local`, `Compare.SameLoads.same_priority`, `Compare.self_first` |
| `Properties.runtimeLimits`, `startupUsed` | `stack_request`, `marker_kept`, `used_everywhere` |
| `Properties.enabled`, `unmarked`, `published` | `feature_shared`, `Directory.noted` |
| `importBinding`, `weakZero` | `Names.import_binding`, `Names.weak_zero` |
| `Host.obligation`, `startup`, `binding`, `selectedBinding` | `Opened.obligation`, `startup`, `binding`, `selected` |
| `Host.Indirect.pending`, `binding` | `Host.Indirect.Scoped.pending`, `OpenedIndirect.binding` |
| `Resolver.definition`, `ordered`, `slot`, `branch`, `address` | `Ran.published`, `Ran.ordered`, `Ran.any`, `Ran.slot` |
| `Resolver.Execution.localSlot`, `namedSlot` | `Ran.slot`, `Ran.named` |
| `Copies.loaded`, `pointer`, `aliases`, `direct`, `pc32` | `Copied.loaded`, `pointer`, `aliases`, `Image.symbol_copied` with `field_loaded` |
| `Copies.sameStorage`, `disjointStorage` | `Copied.same_storage`, `Copied.disjoint` |
| `Compare.sameBinding`, `Pointers.samePointers`, `Local.displacement`, `sameTarget` | `same_memory`, `Compare.SameLoads.same_address`, `Compare.Agreement.section_loaded` |
| `Compare.Scope.equivalent` | `Compare.SameRun.found` |
| `Compare.Code.sameFunction`, `Compare.Exit.sameExit` | `Compare.SameCalls.functions`, `Compare.SameCalls.exits` |
| `Compare.Chain.sameExit`, `stateAgreement`, `Startup.startupAgreement`, `sameData` | `Compare.SameRun.exits`, `final`, `startup` |
| `RuntimeCompare.Application.sameLookup`, `sameCopy` | `Compare.Both.same_lookup`, `Compare.Both.same_copy` |
| `RuntimeCompare.Startup.sameCallbacks` | `Compare.SameStart.same_functions` |
| `RuntimeCompare.Leaf.equivalent` | `Compare.SameSupply.same_variable` |
| `Compare.Unwind.Scan.pltCfa`, `pltCaller`, `splitRule`, `RuntimeCompare.Unwind.splitCaller`, `headerCaller`, `boundCaller`, `protectedFrame` | `Unwinding.PltAt.late_caller`, `first_caller`, `plain_caller`, `loadedHead` |
| `RuntimeCompare.coldSlot` | `first_call` |
| `RuntimeCompare.Application.Library.sameImports`, `accounted` | `Compare.Programs.library_imports`, the same `accounted` |
| `RuntimeCompare.Application.Initializers.sameCallbacks`, `Routines.sameProvider`, `loadedPair` | `Compare.Programs.library_callbacks`, `library_routines`, `library_words` |
| `RuntimeCompare.Application.PrivateTls.both`, `sameProperties`, `runtimeReplaced` | `Compare.Programs.library_threads`, `library_properties`, `same_order` |
| `RuntimeCompare.Unwind.fixedSpan`, `sameGuard` | `Compare.same_code` |
| `RuntimeCompare.Unwind.runtimeCall`, `versionedCalls` | `Thread.call_entry`, `call_lands`, `indirect_imports`; in a compared file `Compare.SameLoads.same_address` |
| `RuntimeCompare.Unwind.separateRuntimeCalls` | `calls_apart` |
| `RuntimeCompare.Unwind.handleWords`, `handleAccess`, `handleLoad`, `handleCompare` | `Sight.Points.loaded`, `pointer_loaded` with `field_loaded` |
| `publishedVersion`, `importRow`, `expectedVersion`, `expectedImport` | `Facts.import_version`, `Names.import_version` |
| `LocalBinding.certified` | `Names.public_local`, `Compare.self_first` |
| `Host.word`, `reachable`, `valid`, `Host.Indirect.forAnswers` | the same, which take a `Host.Asked` |
| `Copies.assignment` | `Copied.loaded`, `aliases` |
| `Compare.readAfter`, `Compare.payload` | `Compare.SameLoads.same_address`, `Compare.Agreement.section_loaded` |
| `Compare.Chain.certifyComplete`, `searchComplete`, `sameExitAt`, `sameWrites` | `Twin.found`, `Twin.search`, `Twin.exits`, `Twin.writes` in `Compare.Chain`, for any `Program` |
| `Compare.Unwind.sameRules`, `Scan.rule`, `Scan.coverage` | `Unwinding.rulesAt`, `matched`, `covered` |
| `Compare.Unwind.called`, `Independent.sameOrder` | `Compare.SameCalls.functions`, `Compare.Both.libs`, `Compare.Programs.same_order` |
| `RuntimeCompare.relative`, `body`, `loadedCode` | `Compare.same_code`, `Sight.Leads.loaded` |
| `RuntimeCompare.Unwind.follows`, `sameRequest`, `localField` | `Compare.SameLoads.same_address`, `Sight.Leads.loaded` |
| `RuntimeCompare.Unwind.dataAddress`, `fixedAddress`, `loadedFunctions`, `loadedData` | `Sight.Points.loaded`, `Sight.Leads.loaded` |
| `RuntimeCompare.Unwind.loadedAddress`, `loadedWord`, `sameWord` (vtables) | `Sight.Points.loaded` for both files |
| `RuntimeCompare.Unwind.resolved` | `Unwinding.loadedClasses`, `sameClasses` |
| `RuntimeCompare.Startup.invokes`, `sameCalls`, `Crt.frame` | `Compare.SameStart.same_routines`, `Compare.same_code` |
| `RuntimeCompare.site`, `service`, `sameImport`, `observe`, `observeAt`, and the same in `Shared` | `Compare.found_finds`, `equivalent`, as in the [thread-local table](link-tls.md#the-same-results-without-a-profile) |
| `RuntimeCompare.operand`, `supplied`, `evaluated`, `localDynamic` | the same |
| `RuntimeCompare.Application.chosen`, `requested`, `gotField`, `gotWord`, `bothGot` | `Compare.Programs.same_import`, `Compare.same_memory` |
| `RuntimeCompare.Application.copied`, `copyField`, `copiedBytes` | `Compare.Programs.same_copy`, `Copied.loaded` |
| `Publication.MixedPair.copies`, `executions`, `bindings` | `Compare.Both.same_copy`, `Compare.SameResolvers`, `Compare.Both.same_lookup` |
| `Publication.Capture.occurrence`, `inputFiles`, `selection` | `Request.Chooses.why`, `Settles`, `Request.Chooses.come` |
| `Publication.Capture.ordinal` | `Choosing.History.order`, `Choosing.libraries_ordered` |
| `Publication.Capture.live` | `Live.select_exact`, `prepare_sections`, `prepare_rooted` |
| `Publication.Capture.origin`, `Publication.provenance` | `uses_disk` in `LinkReference.System`, `InputRow.x86`, `Plan.Traced.cause` |
| `Publication.Capture.actual`, `retained`, `Publication.predicted` | `Choosing.executed`, `needed_chosen`, `Graph.Checked.sameNeeded` |
| `Publication.Capture.joint`, `complete`, `Publication.records` | `request_caused`, `Compare.OnlyAsked.cause`, `Compare.write_listed`, `Graph.Checked.asked` |
| `Publication.Capture.Graph.outputs`, `Graph.member` | the same in `LinkReference.System.Graph` |
| `Publication.Program.loaderFlags` | `Facts.directory`, and for other linkers `Compare.manners` |
| `Publication.Program.routed`, `origin`, `path`, `delivered`, `joint` | `field_loaded`, `pointer_loaded`, `Compare.SameLoads.same_address`, `Operands.Kept.loaded` |
| `Publication.Program.literal`, `sameByte`, `Publication.coverage` | `section_loaded`, `Compare.Agreement.section_loaded` |
| `Publication.Program.protectedPages`, `placement` | `relro_stable`, `Facts.symbols` with `section_loaded` |
| `Publication.Program.published`, `accounted`, `distinct` | `Facts.symbols`, `published_exact`, `Facts.numbered` |
| `Publication.Program.searchable`, `versions` | `Directory.lookup`, `Names.import_version`, `export_version` |
| `Publication.provider`, `Publication.loaded` | `Names.import_version`, `Compare.Programs.same_import`, `Compare.SameLoads.same_address` |
| `Publication.MixedPair.transfer`, `eagerExecution`, `lazyExecution` | `Copied.loaded`, `Ran.slot`, `Compare.SameResolvers` |
| `TlsUse.dynamicAddress`, `firstDynamic` | `Thread.Both.reach` with `Thread.dynamic_address`, `Thread.first_dynamic` |
| `RuntimeCompare.descriptorStub` | `Unwinding.DescriptorStub.enters` |
| `RuntimeCompare.Unwind.loadedName`, `sameType`, `classPointer` | `Unwinding.ClassAt.loadedName`, `Unwinding.sameType`, `Sight.Points.loaded` |
| `RuntimeCompare.materialized`, `conditionalType`, `selectedType`, `Unwind.guardWord` | `Operands.Kept.loaded`, `Direct.loaded`, `Kept.moves`, `selected` |
| `RuntimeCompare.entry`, `invokes` (startup code), `startupAt` | `Facts.start` with `Operands.Kept.loaded` and `Direct.loaded` |
| `RuntimeCompare.unsizedEntry`, `unsizedExtent` | `Facts.attributes`, `Compare.sections_apart`, `Compare.same_code` |
| `entry` (a call), `dispatchTls` | `call_loaded`, `call_goes` |
| `publishedRequest`, `bindingMode` | `Directory.late`, `Directory.binding_mode` |
| `TlsStartup.service`, `rustData`, `typeAgreement` | `Names.import_version` and `import_binding`, `Compare.Programs.same_import`, `Sight.Points.agree` |
| `Compare.fetchAfter` | `constant_loaded`, `section_loaded` |
| `inScope` | `Compare.Both.libs`, where the file itself is the root of each search |
| `RuntimeCompare.encoding`, `Shared.sameNamed` | `Compare.found_kept`, `Compare.equivalent` |
| `SharedLanguage.external` | `external_row` in `LinkReference.Dynamic.TlsUse.Dependencies` |

### Stream 110: thread-local proofs

Finished. [The table](link-tls.md#the-same-results-without-a-profile) says which theorem about planned images replaces
each one that used `Job`. `TlsScope`, `TlsScopeProofs` and `TlsCrtProofs` are left and take any program. [Stream 111](#stream-111-unwinding-proofs) has
`TlsRtti`, `TlsActions` and the exception theorems of `TlsLanguageProofs`.

### Stream 111: unwinding proofs

Port the theorems about unwinding, exceptions and class descriptors: `RuntimeRange*`, `RuntimeHandler*`,
`Catch*`, `Rtti*` and `Search*`, with `TlsRtti`, `TlsActions` and the unwinding part of `TlsLanguageProofs`.

**Finished.** Each holds for planned images, as [system links](system-link.md#in-memory) describe, and
[`SystemLinkUnwindBoth`](../verification/SystemLinkUnwindBoth.lean) joins them for two files of one command.
`Catch*`, `Rtti*`, `Search*`, `RustPersonality*` and `VirtualPath` never needed `Job` and are left. Stream 108 deleted the old
statements about `Subject` and `TlsStartup.Image`.

This is what replaces each. The old names are in `LinkReference.Dynamic`, the new ones in
`SystemLink.Unwinding`, except for those of `Sight` in `SystemLink`.

| Old theorem | New theorem |
| --- | --- |
| `RuntimeCompare.Unwind.matched` | `matched` |
| `RuntimeCompare.Unwind.covered` | `covered` |
| `RuntimeCompare.Unwind.loadedInitial` | `FrameAt.loadedInitial`, `FrameAt.initialized` |
| `RuntimeCompare.Unwind.rulesAt` | `rulesAt`, `Unwound.body` |
| `RuntimeCompare.Unwind.retainedHelper` | `retainedHelper` |
| `RuntimeCompare.Unwind.handlerFor` | `covered`, `Described.At.loadedHandler` |
| `RuntimeCompare.Unwind.compared` | `compared` |
| `RuntimeCompare.Unwind.atPC` | `atPC` |
| `RuntimeCompare.Unwind.sameConversion` | `sameConversion` |
| `RuntimeCompare.Unwind.Search.placement` | `placement` |
| `RuntimeCompare.Unwind.Search.loaded` | `sameHandler` |
| `RuntimeCompare.Unwind.RustPersonality.loaded` | `samePanic` |
| `RuntimeCompare.Unwind.record` | `Sight.Still.part` |
| `RuntimeCompare.Unwind.common` | `FrameAt.common` |
| `RuntimeCompare.Unwind.loadedProgram` | `FrameAt.loadedProgram` |
| `RuntimeCompare.Unwind.handlers` | `Described.At.loadedHandler` |
| `RuntimeCompare.Unwind.lookup` | `FrameAt.lookup` |
| `RuntimeCompare.Unwind.loadedHeader` | `Indexed.loadedHeader` |
| `RuntimeCompare.Unwind.loadedRow` | `Indexed.loadedRow` |
| `RuntimeCompare.Unwind.loadedTable` | `KnownAt.loadedTable` |
| `RuntimeCompare.Unwind.attachedData` | `controls` |
| `RuntimeCompare.Unwind.loadedType` | `KnownAt.loadedType` |
| `RuntimeCompare.Unwind.personalityValue` | `RoutineAt.loaded` |
| `RuntimeCompare.Unwind.loadedHandler` | `Described.At.loadedHandler` |
| `RuntimeCompare.Unwind.loadedClass` | `ClassAt.loadedClass`, `loadedClasses` |
| `RuntimeCompare.Unwind.sameClasses` | `sameClasses` |
| `TlsStartup.rebased` | `Sight.Points.loaded` |
| `TlsStartup.loaded` | `loadedClasses` |
| `TlsStartup.handlerPath` | `handlerPath` |
| `TlsStartup.virtualHandler` | `virtualHandler` |
| `TlsStartup.catchObject` | `catchObject` |
| `TlsStartup.controls` | `controls` |
| `TlsStartup.picked` | `picked` |
| `TlsStartup.pickedImport` | `pickedImport` |
| `TlsStartup.pickedClass` | `pickedClass` |
| `TlsStartup.panicPad` | `panicPad` |
| `TlsStartup.reached` | `FrameAt.lookup`, `FrameAt.common`, `RoutineAt.loaded` |
| `TlsStartup.dispatch` | `RoutineAt.loaded` |
| `TlsStartup.staticDispatch` | `Unwound.staticRoutine` |
| `TlsStartup.exceptionTable` | `Described.At.loadedHandler`, `FrameAt.loadedProgram` |
| `TlsStartup.handler` | `KnownAt.loadedType`, `Installed.class_` |

### Stream 112: input selection proofs

Finished. The theorems about as-needed libraries, archives, competing definitions, tentative storage, collection and exports
hold for [planned images](system-link.md#which-inputs-it-has), starting from the command line. Of the old modules, those without `Job`
(`Selection*`, `ProgramRetention`, `Archives*`, `RegularIndex`, `Weak*`, `Common*`, `Gc*`, `Admission`, `PieExport*`) are left as far as something
uses them or a theorem needs them.

This is what replaces each. The old names are in `LinkReference.Dynamic`, the new ones in `SystemLink`.

| Old theorem | New theorem |
| --- | --- |
| `Selection.ordered` | `Choosing.libraries_ordered` |
| `Selection.unique` | `Request.Chooses.unique` |
| `Selection.append` | `Choosing.loads_grow` |
| `Selection.admitted`, `first`, `indirect` | `Choosing.admitted`, `first`, `indirect` |
| `Selection.strongKeys_iff`, `offeredTLS` | `SharedFile.summary_exact` |
| `Selection.published`, `publishedTLS` | `needed_chosen` |
| `Publication.Retention.numbers` to `executed` | `Choosing.visits_retained`, `Choosing.executed` |
| `Archives.indexed`, `physical`, `memberInput`, `slot`, `selectedInput` | `archive_members`, `Request.Chooses.why` |
| `Archives.extracted`, `drain_eq` | `CoreLink.Search.settles_iff`, `Settles.unique`, `settle_exact`, `Lazy.pass_chooses`, `Lazy.Rules.unique` |
| `Archives.test_eq` | `CoreLink.Table.Settled.wants_exact` |
| `Archives.spelling`, `defaultKeys`, `liftedSlot` | `default_names`, `ObjectFile.summary_exact` |
| `Archives.environmentKeys` | `Choosing.History.open_iff` |
| `Batch.Index.ordered`, `matching` | `Resolved.collect_noted` |
| `Batch.selected` | `wins_exact`, `Choosing.History.owner_wins`, `strong_exact` |
| `Batch.mandatoryWins`, `importBinding` | `Resolved.Noted.marks`, `settleNames_exact`, `import_binding` |
| `weakZero` | `Names.weak_zero` |
| `Batch.Common.requirements` | `Choosing.History.common_exact` |
| `Batch.Common.planned` | `Linkage.allocate_stored` |
| `Batch.Common.loaded` | `common_loaded` |
| `Batch.Common.swept` | `prepare_sections`, `common_loaded` |
| `GcData.collected`, `GcOrdinary.collected`, `GcRuntime.retained`, `exceptional` | `Live.select_exact`, `prepare_sections` |
| `GcOrdinary.exported`, `pin`, `edge`, `together` | `Live.Kept.root`, `own`, `reference`, `group` |
| `GcRuntime.reachable` | `Live.Kept.frame` |
| `GcRuntime.omitted` | `Live.Selection.sections` |
| `GcOrdinary.selected` | `Choosing.compete_exact`, `Choosing.History.groups` |
| `GcOrdinary.strong_iff` | `ObjectFile.summary_exact`, `Lazy.needed_iff`, `Trimmed.exact_`, `needed_chosen` |
| `GcTables.preserved`, `placed`, `ordered`, `compacted` | `Frames.rebuild_exact`, `section_loaded` |
| `GcRuntime.cell` | `Live.Selection.copied` |
| `sharedLibrary`, `Provider.admitted`, `InputFile.identity` | `SharedFile.read_exact` |
| `InputFile.placed` | `Choosing.History.order` |
| `Pie.reachable` | `mentioned_iff` |
| `Pie.unchanged`, `kept` | `exported_program`, `published_exact` |
| `Pie.copyRows`, `finished` | `published_exact`, `Facts.symbols` |

In these cases the new theorem says something else, because the linker does. Ask Kevin before deleting the old ones:
- `Archives.indexed`: the linker reads the symbols of each member and ignores the index of the archive.
- `GcTables.*` and `GcRuntime.cell`: it keeps a needed exception table or section of type pointers whole, instead of removing
  the entries of dead functions. Only `.eh_frame` is copied record by record.
- `Pie.reachable`: a program publishes what any library of the link mentions. The older command also followed libraries that only
  other libraries name.

## Stream 113: faults that other streams found

Streams 9 and 73 reported six faults on 2026-12-23. A stream that finds another one can add it here.

**Finished.**

- **i386.** As ld.lld, Bald gave a PIE's own indirect function an address that only works with the program's
  `%ebx`, like LLD. [The stub](compatibility.md#32-bit-x86) now works for every caller.
- **x32.** [Programs](compatibility.md#x32) at a fixed address and PIEs take a PLT entry or a copy for a library's names,
  and a PIE's pointers to its own indirect functions are relocated. The C and C++ programs of `system_link_arch.py` and
  `system_link_arch_languages.py` ran on a Debian kernel in QEMU.
- **Archives.** As ld.lld, Bald keeps [the weak definition](output-order-policy.md#requirements) that LLD reads first. It also no
  longer loads members that only need each other, which could end in a duplicate symbol.
- **Section headers.** [The checker](link-debug-check.md) rejects every change of a bit but those that do no harm.
- **Mach-O seed 69.** Bald refused a GOT load of `section$end$` in front of thread-local variables. That was fixed
  before this stream began, and `tlv_got_refusal.rs` tests it.
- **Resolvers that read too early.** Stream 108 found that a library linked by Bald as ld.lld, or patched in either mode,
  could run its own IFUNC resolver before relocating what the resolver reads. [The order](dyn-order.md#sorting-and-publication)
  is now GNU ld's in full links and patches. LLD still has this fault.

Faults found since are in [stream 115](#stream-115-differences-in-balds-dynamic-names).

## Stream 114: dynamic links like GNU ld and LLD

Moving the tests of [stream 108](#stream-108-the-older-dynamic-linker) to the one Lean linker found these differences. Where a test
expects one, change the test with the linker. All test names are in `verification/`.

**Finished.** Every program of the tests that GNU ld or LLD links also links and starts with ours, or fails to start in the same way.
`--flavor` decides whose rules apply:

- **[Libraries behind others](system-link.md#libraries-behind-others).** Like GNU ld, the linker follows DT_NEEDED through `-rpath-link`,
  `-rpath` and the paths in the files. It exports the names that these libraries need from the program. In LLD's mode it does not look for files,
  but every library of the command counts, even one that `--as-needed` drops.
- **Names with versions.** A library that asks for `x@V` no longer gets the program's plain `x`. Before, we refused some
  programs that both linkers link, and in others the program's own function replaced the library's.
- **Archives.** In LLD's mode, an archive lists a member that defines `x@@V` only as `x`, and a program exports it without the version.
  Of the 432 cases in `link_dynamic_archives.py`, 48 differed from GNU ld or LLD. Now 2 do, for one reason that is listed below.
- **Copies.** In GNU ld's mode, the linker already kept a name with the earlier library. `link_dynamic_copy_alias.py` now tests both modes.
- **The comparison** takes a GNU ld file that names its own protected thread-local variable. `SystemLinkUnwindMain` refuses a record
  without the exception data that its CIE announces.

Theorems that say something else than before: `exported_program` and `settleNames_exact` also speak of
the libraries outside the link, and `Lazy.pass_chooses` of the names that an archive lists. `program_around`,
`complete_exact` and `Needed.libraries_exact` are new.

Not run with these changes: the UEFI test (`system_link_efi.py`), `system_link_compare_plain.py` and CI.

These differences are left. Another linker refuses each of these links, and we make a file:
- If GNU ld does not find a library that another one needs, it refuses the program when a name is still open. To find
  the same files, our linker would also have to read `/etc/ld.so.conf`, LD_LIBRARY_PATH and LD_RUN_PATH.
- GNU ld overlooks an archive member that defines `x@@V` if a library before it has an old `x@V` (`missed` in
  `link_dynamic_archives.py`).
- GNU ld refuses a wrong archive index. We ignore the index, like LLD.
  `link_runtime_archives.py` expects the same output for a wrong index.
- GNU ld refuses a section group with member 0 or a member without `SHF_GROUP`, the address of an indirect function plus an offset,
  `R_X86_64_NONE` for a dynamic name, and TLS code whose sequence is damaged. LLD takes most of them. No test has them.
- LLD refuses a relocation to a strong definition in a dropped COMDAT group. `link_libc_inline.py` expects the same output as without the change.

In the comparison, one difference is left. A GNU ld that writes DT_RPATH by default, as its own build does unlike that of Ubuntu, gets
"dynamic search paths differ", since we write DT_RUNPATH. Four tests fail with such a build of 2.44.

## Stream 115: differences in Bald's dynamic names

**Finished.**

- **`_end` after an incremental link.** The end of the text had the same fault. A plugin, a library or the edited object itself
  could read `etext`, `_edata`, `__bss_start` or `_end` and miss code or data that a patch had added. Such an edit now
  [links in full](compatibility.md#incremental-layout).
- **Versions and copies, as ld.lld.** Both differences are [deliberate](compatibility.md#dynamic-linking-and-symbols). Bald does what GNU ld does,
  because with LLD 23 a library can use another definition than it would find without the difference.

**Deferred.** Kevin Heavey decided on 2026-12-24 to leave Bald and the Lean linker as they are until the main proof is
finished. No known program needs these. Look at them again after the main proof, or earlier if a real program hits one.

- **Another pass over an archive.** GNU ld goes through an archive again only if a member that it loaded added a new undefined
  or COMMON name. A COMMON symbol that replaces a weak definition adds none. Bald and the Lean linker go on until nothing is
  added. So for an archive with a strong, a weak and a COMMON definition of `f`, in this order, of which the last two are
  loaded for other names, both load the strong one and GNU ld does not. Stream 80 found this with random links.
  If the order is weak, strong, COMMON, only the Lean linker loads the strong one. The claims about Bald leave both kinds
  out (`Overtaken` in [LinkReferenceEquivalence](../verification/LinkReferenceEquivalence.lean)).
  It is not about dynamic names, and needs a change in Bald and in the Lean linker.
- **A strong definition behind a weak and before a COMMON one.** GNU ld and Bald skip it, since the name was defined when they
  passed it. The Lean linker [loads it](link-reference.md). `Overtaken` leaves these links out too.
- **Ready for later.** The branch `claude/stream-119-search` (eacf22de2d) has GNU ld's rule for both cases in the Lean linker and in the short description,
  with the proof that they select the same files. The source of binutils 2.42 confirms the rule (`elf_link_add_archive_symbols` and `bfd_link_add_undef`): an archive or
  a group is searched again only if a loaded member had a strong reference to a new name or COMMON storage for one, and one search never looks again at a name that had a
  definition with contents. An archive alone gets no second search after that, a group does. For strong, weak and COMMON in this order a test confirms
  that Bald loads the strong one, alone and in a group, so Bald needs a change as well.

## Stream 116: a faster Lean checker

**Finished.** [All seven Mold workloads](translation-validation.md#the-seven-mold-workloads) are checked within 16 GB, the largest with 17 million
references in 380 s. The checks of symbols, debug information and `--emit-relocs` records
[work with `--icf`](link-debug-check.md#folded-functions) again. A debug link of Bald takes 117 s and 7 GB instead of 260 s and 12.7 GB.
Most options that Lean had stopped supporting work again, and [the document](translation-validation.md#what-is-no-longer-rejected) lists the rest.

**Left open**
- [Section comparison now runs in one thread](lean-comparison-speed.md). Sharing the plan across tasks cost extra CPU. Improving wall time for batches on several cores remains open.
- Measure Firefox and Clang debug captures with [on-demand replay](link-capture.md#measuring-peak-memory).

[Zstd debug sections](link-debug-check.md#compressed-debug-information) now have a Lean decompressor.

## Stream 117: common options that the reference refuses

The most common options are done. In GNU ld's and in LLD's mode, the reference takes

- [`--package-metadata`](link-output.md#package-metadata), with the escapes of each linker,
- [`-Ttext`, `-Tdata`, `-Tbss` and `--section-start`](system-link.md#addresses-on-the-command-line), with and without a script,
- [`-n` and `-N`](system-link.md#without-pages),
- [`--error-rwx-segments` and `--error-execstack`](link-options.md#supported), which only GNU ld has,
- [`--print-archive-stats` and `--why-extract`](link-output.md#archive-reports) for regular ELF archives on successful system links, with a single strong cause per extraction for reasons,
- [the reports](link-output.md#reports) `-t`, `-y`, `--cref`, `--print-gc-sections` and `--print-memory-usage`,
- [`-d`, `-dc`, `-dp`, `-Ur`, `--unique` and `--force-group-allocation`](link-output.md#relocatable-output), for `-r`, and
- [`--copy-dt-needed-entries`, `--add-needed`, `--retain-symbols-file`, `--default-symver`, `--version-exports-section`, `--undefined-glob` and `--noinhibit-exec`](link-options.md#supported).

Version scripts and dynamic lists can have [patterns in `extern "C++"`](link-options.md#patterns-for-c-names) in GNU mode. The claim leaves them out, because nothing is proved about the text for a C++ name.

`unshared` in [LinkReferenceEquivalence](../verification/LinkReferenceEquivalence.lean) leaves all of these options out of the claims. The tests are
`system_link_options.py`, `system_link_placed.py`, `system_link_reports.py` and `link_relocatable.py`. They compare the files and texts with those of GNU ld, LLD and Bald.

Bald lost the `.note.package` sections of the inputs with `-r --package-metadata`, and warned about an empty text. Of several `--unique=PATTERN`,
it used only the last. With `--version-exports-section`, it ignored the new version if there was a version script too, wrote an empty version
name, and with `-r` marked `.exports` for removal by the next link. All are fixed.

**Next**: the first row of [the rest](#options-that-the-reference-refuses), then the others in their order, one family at a time.

**Left open**
- We print no warning about a writable and executable segment or an executable stack, so `--fatal-warnings` does not refuse them, unlike in GNU ld.
- A freestanding static program whose object asks for an executable stack is an error, unless the command has an option such as `-z execstack`. GNU ld links it.
- LLD 22 refuses an object that asks for an executable stack without `-z execstack`. In its mode we give the program an ordinary stack.
- With `OVERLAY` in a script, or with options such as `--relax-gp`, these options are errors, except `-t`, `-y` and `--cref`.

## Stream 118: the claim for every ELF output

**Finished, apart from the answers of other streams below.** [Equivalence](link-claim.md) states the claim for every kind of x86-64 output, and it is proved for the
reference (`reference_equivalence`). Since 2026-12-26 it also covers freestanding static programs, so there is one claim for every x86-64 link without a script. Its links take
[the system stages](system-link.md#stages). The claim of streams 79 to 90 was its first half. It is now [an intermediate form](claim-stages.md#freestanding-links) of the finished proofs.
[The guide](link-claim.md) says what to read, what is assumed, how long the claims are and how they were tested. No stage of Bald is proved to meet the claim yet.

[The survey](link-claim.md#which-real-links-it-is-about) asks whether the claim covers a real link. Of 760 small links that `gcc`, `g++`, `clang`,
`clang++` and `rustc` made on 2026-12-25, it covers all, among them 137 freestanding static ones and all 66 with a C library.

**To agree with other streams**
- 80, 86, 88 and 90: the more general statements in the table below, if their proofs are not too far.

### What carries over

The claim starts from `Selection`: options, files, definitions and sections, without addresses. A theorem about one of Bald's functions
mostly carries over. A theorem in the words of `Demand`, `Target` or `Plan` belongs to the freestanding stages and needs a second version.

| Stage | Holds for every kind | State more generally | New |
| --- | --- | --- | --- |
| 79 Read objects | All of `ParseClaim`. An object does not know the output kind | Nothing | Shared libraries as inputs: symbols, versions, soname, needed libraries |
| 80 Archives | Indexes, `pick`, `ScanOrder`, the worklist | The search, over any set of names that are defined or wanted. A library defines and wants names too | `--as-needed`, libraries between archives, libraries behind libraries |
| 81 Names | The winner among objects, COMMON, COMDAT groups | `Bound`, for a definition in a library | Versions, visibility, version scripts, what a file exports, and names that a library needs |
| 82 Live sections | The marking loop | The roots, which include exports. `Means` only asks that what a kept section refers to is kept, so the comparison with the reference's own set (`Live`) is not needed | Nothing |
| 83 Order | Names of output sections, places of inputs, order of constructors | `Arranged`, without `Plan`. Conditions `overlaps`, `constructors`, `startup routines`, `section ranges` | Room for `.got`, `.plt`, `.dynamic`, `.dynsym` and the other tables |
| 84 Merging | Everything about pools and entries | `Merged` as "the entry's bytes are at its address". `Means` asks for no more, so it needs no `Plan` | Nothing |
| 85 Addresses | LOADs, values of symbols, the thread-local block | Any base address, more segment types, thread-local offsets in shared objects | RELRO with bound and lazy slots, `_DYNAMIC`, values of dynamic symbols |
| 86 Scan | The class of each relocation, the walk over a section, and [which GOT word, PLT entry, copy or word for the loader](aeneas.md#small-crates-from-one-catalog) each relocation asks for, IFUNCs included, and that this is enough for [`Means`](claim-stages.md) if the tables hold it. In GNU mode [a link that uses an undefined name fails](aeneas.md#small-crates-from-one-catalog) | [refuses_of](../verification/aeneas/RefusedUses.lean) derives `ScanClaim.refuses` from `reports`. [scan_complete_of](../verification/aeneas/ScannedRows.lean) derives `ScanClaim.complete` from `Scans`. Left: `reports`, which needs the ranks and strong references of stream 81, and `Scans`, which [linked_scanned](../verification/aeneas/ScanLinked.lean) proves for each file of a static link at fixed addresses without IFUNCs. `Sent`, `Closed` and the calls of the driver are still assumed | Slots shared between relocations |
| 87 Contents | The formula and its range for a given target address | The address is that of a slot or PLT entry. Changed GOT and thread-local code | Dynamic relocations, RELR, words of the GOT, PLT code |
| 88 Unwinding | Search table, choice of records, contents | Personality and exception table through a GOT word or relative to the code. Absolute encodings that a PIC output changes are outside the claim, since the Lean linker refuses them | The list that a static program without `--eh-frame-hdr` registers |
| 89 Headers | ELF header, section headers, build ID | The type of the file and the list of segments | Dynamic section, strings, symbols, hash tables, version tables |
| 90 Arguments | Words, response files, directories, common options | `Arguments` in the words of `Job`, before the kind of output matters | Interpreter, soname, run paths, version scripts, `-Bsymbolic`, `-z` options, and libraries found by `-l` |

### Proposed streams

120 to 125 and 129 have started. The others
need a new session, which Kevin Heavey has to approve. "After" says what has to be there first.

| Stream | Claim | Start with | After |
| --- | --- | --- | --- |
| 120 Stages for all kinds | One statement for each stage, and a join that gives `SystemEquivalentIf` from them, like `BaldStages` and `BaldJoin`. The conditions of `Means` say what each writer owes | `Case.conditions`, `Selection`, and [the driver](aeneas.md#the-elf-driver) | Nothing. First of all |
| 121 Shared libraries as inputs | Bald reads the same symbols, versions and names from a library as `SharedFile.read`, and keeps the same libraries | `bald-dynamic`, `bald-dso-definitions`, `bald-dso-selection-policy`, `bald-dso-group-rescan` | 120, 79 |
| 122 Selection | Both load the same members and choose the same definitions, with libraries, versions and visibility. The kept sections are closed under references. [Statement](claim-stages.md#selection) | `bald-resolve-dso-lookups`, `bald-resolve-dso-commons`, `bald-version-script-scope`, then the proofs of 80 to 82 | 121, 80 to 82 |
| 123 Slots | Each relocation gets the GOT word, PLT entry, copy or dynamic relocation that `Means` asks for | `bald-reloc-scan-x86-64`, `bald-layout-dyn-got`, `bald-layout-dyn-plt`, `bald-layout-dyn-copies` | 120, 86 |
| 124 Dynamic tables | Symbols, strings, hash tables, versions and the dynamic section say what `exports`, `requests`, `hashed` and `directory` ask for | `bald-layout-dyn-gnu-order`, `bald-dso-gnu-hash`, `bald-output-dyn-symbols`, `bald-output-dyn-tables` | 120 |
| 125 Layout | Sections, tables, RELRO and the thread-local block in the segments of every kind | `bald-layout-builtin-segments`, then the proofs of 83 to 85 | 120, 83 to 85 |
| [126 Contents](#stream-126-contents) (started) | Fields, GOT words, PLT code and dynamic relocations | `bald-output-apply-x86-64`, `bald-x86-got-relax`, `bald-output-plt`, `bald-output-dyn-relocs`, `bald-elf-relr` | 123, 87 |
| 127 Unwinding and startup | Records in position-independent output, and what `libc.a` runs before `main`. [Statement](claim-stages.md#unwinding) for the records | `bald-eh-frame-rewrite`, `bald-plt-unwind`, `bald-iplt-table` | 120, 88 |
| 128 Arguments | [Proved](aeneas.md#command-lines-of-an-ordinary-elf-link) in stream 90 for the words that it covers (`CommandAsked`). Left are `PatternClaim`, and the step from the state of the parser to `LinkArgs`. [Statement](claim-stages.md#arguments) | The proofs of 90 | 120, 90 |

Order: 120 first, beside [129](#stream-129-the-limits-of-the-reference), which has started. Then 121, 123, 124 and 125 at once, as soon as their stage has a statement. 122, 126, 127 and
128 follow the present streams that they build on. The work that is really new is in 121, 123, 124 and the PLT and dynamic relocations of 126.

[Stream 119](#stream-119-a-short-description-of-a-correct-program) can start from `Means` and `Shows`, which it has to derive its description from,
and does not wait for the streams above.

### Faults that this stream found

In the reference:

- **Fixed.** It linked a program that hides a symbol which a library needs. In GNU mode this is an error now if the
  section of the symbol is kept, as in GNU ld and Bald.
- **Fixed.** It failed with "invalid output segment extent" if the writable data has only zeros.
- **Fixed.** The comparison never ended for a file with a huge version count or a huge interpreter, and it did not follow the resolver
  of an indirect function that nothing else leads to.
- The others are fixed too, by [stream 129](#stream-129-the-limits-of-the-reference).

In GNU ld 2.42: with `-static-pie --export-dynamic`, a program with thread-local variables crashes. It leaves thread offsets for a loader that does
not run. Bald and the reference are right.

In Bald, nothing that breaks the claim. With 1,500 random links it linked everything that the reference linked, and each file was right,
apart from the differences in `System.beyond`.

## Stream 121: shared libraries as inputs

Prove `LibraryClaim` of stream 120 about `SharedObject::parse_with_policy` in `bald-dynamic`. Aeneas translates the parser as it ships, with
`definition`, `copy_alignment`, `enlarges_common` and `displaces_common`, and Lean accepts the result. These parts stay outside:
- `records.rs` and `cell.rs` in `bald-dso-definitions`, for which `Cells` below is the model.
- `join_runs` there, which writes the lists of keys in parallel. Aeneas makes ill-typed Lean of its closure.
- `tables_trusted` and `several_workers`, which read the state of the process. A proof has to hold for both answers.
- `property_features`, which matters only for other processors.
- `Lookup::distinct`, which decides the order in which Bald walks the names.
- `Iter::next`, which walks the definitions. Aeneas rejects its loop over an iterator behind `&mut self`. So `Definitions::keys` has a proof only for libraries
  in which no name has two definitions, and `iter` and `values` have none.

All proofs are about one translation, the catalog entry `dynamic`, with both settings of overflow checks.

**Proved: `sound`.** [sound](../verification/aeneas/DsoClaim.lean): if `parse_with_policy` accepts a library in GNU mode, and `SharedFile.read` reads the same bytes as a library
for x86-64, then `Library.Reads` holds. The library has to be `intact`, and its hash table has to lead to its definitions (`Covers`). The main steps are:
- Both read the same section headers and symbols ([DsoSame](../verification/aeneas/DsoSame.lean)), defined versions ([DsoVersionNames](../verification/aeneas/DsoVersionNames.lean))
  and needed versions ([DsoVerneed](../verification/aeneas/DsoVerneed.lean)).
- `definition` finds the first symbol of the reference with the name, or the definition of a version, which the reference leaves out ([first_ok](../verification/aeneas/DsoReference.lean)).
- Its record has the reference's fields: the alignment, whether anything can change it, and how it meets tentative storage ([is_ok](../verification/aeneas/DsoFields.lean)).
- The own name, the needed libraries and the folders ([DsoIdentity](../verification/aeneas/DsoIdentity.lean)) and the requests in their order ([DsoRequests](../verification/aeneas/DsoRequests.lean)).
- `intact` gives all that these steps ask of a library ([DsoIntact](../verification/aeneas/DsoIntact.lean)).

**Proved: `complete`.** [complete](../verification/aeneas/DsoComplete.lean): if `SharedFile.read` reads a library for x86-64 that is `tidy`, `parse_with_policy` accepts
it in GNU mode. With `sound` this is `LibraryClaim` ([claim](../verification/aeneas/DsoComplete.lean)). The main steps are:
- `tidy` gives what the parser checks, in the words of the reference ([tidy_ok](../verification/aeneas/DsoTidy.lean)). If the reference reads the versions, each index that a
  symbol uses has one.
- Each part of the parser accepts such tables: the [versions](../verification/aeneas/DsoAccept.lean), the [needed versions](../verification/aeneas/DsoAcceptNeeds.lean), the
  [symbols and their hash table](../verification/aeneas/DsoAcceptTable.lean), [one symbol](../verification/aeneas/DsoAcceptSymbol.lean), their
  [scan](../verification/aeneas/DsoAcceptScan.lean), the [dynamic section](../verification/aeneas/DsoAcceptDynamic.lean) and the
  [file](../verification/aeneas/DsoAcceptFile.lean). No sum overflows, because the file is smaller than 4 GiB.

These proofs use the predicates `Gives` and `Accepts` of [DsoReturns](../verification/aeneas/DsoReturns.lean), which go forward from call to call.

**Proved** for the parser in GNU mode. [parse_ok](../verification/aeneas/DsoParse.lean): if it accepts a file with one symbol table and one dynamic section, `Comes`
says where each part of the result is from: the headers, the version tables, the symbols with the definitions that a lookup uses, the last DT_SONAME
that is not empty or else the given name, the needed libraries, the folders of DT_RUNPATH or else those of DT_RPATH, and the names that the
library asks others for.
The parts are proved on their own: [headers_ok](../verification/aeneas/DsoHeaders.lean), [read_symbols_ok](../verification/aeneas/DsoLibrary.lean),
[read_dynamic_ok](../verification/aeneas/DsoDynamic.lean) and [tables_ok](../verification/aeneas/DsoTableLoop.lean).

**Proved** for the names that a library asks others for. [refs_ok](../verification/aeneas/DsoRefs.lean): a symbol without a definition adds its name, with
`@` and the needed version if it has one, and whether the library can do without it. The parser refuses a library in which such an index has no version. Which version
an index means is what `parse_verneed` returns. The theorem says nothing about that function.

**Proved** for a name. [definition_ok](../verification/aeneas/DsoLookup.lean): `SharedObject::definition` returns the record of the symbol that `answer`
names, for any name without a zero byte, and never panics. It takes the first strong definition with a default version, or else the first weak one. For `a@V` it takes
the first definition with the name `a` and the version `V`, and for `a@@V` the default definition of `a` if that has the version `V`. The answer is the same from
`.gnu.hash`, from the map, and after another thread built the map. The record has the fields that the symbol table gives it
([filled_ok](../verification/aeneas/DsoRecords.lean)). The theorem needs `Parsed`: the key list has the visible definitions, and the hash table leads
to each of them. Bald uses the hash table only if no name has an `@`, and the theorem relies on that.

**Proved** for the key list. If the parser accepts a symbol, it adds the name of a visible definition, unless that is hidden, and the name with the
version ([symbol_ok](../verification/aeneas/DsoSymbols.lean)). Other symbols add nothing. The parser reads long tables in runs of 4,096 symbols on several
threads. The runs cover all symbols but the first in order ([in_runs_ok](../verification/aeneas/DsoScan.lean)), and the finished list has the names of all
runs in order, and behind them the names with versions ([finish_ok](../verification/aeneas/DsoKeys.lean)). This is the list that `Parsed` asks for
([listed_ok](../verification/aeneas/DsoListed.lean)) if the string table ends with a zero byte and the first symbol is no definition.

**Proved** for the readers in `bald-dso-tables`. Each theorem is about what a reader returns without an error:

| Reader | Theorem | What it says |
| --- | --- | --- |
| `cast_slice` | [cast_ok](../verification/aeneas/DsoStrings.lean) | The records at this place of the file, as many as asked for |
| `linked_strtab` | [linked_ok](../verification/aeneas/DsoStrings.lean) | The bytes of the string table that the section links to |
| `c_str` | [name_ok](../verification/aeneas/DsoStrings.lean) | The name at the offset, up to its zero byte |
| `dynsym` | [dynsym_ok](../verification/aeneas/DsoSymtab.lean) | The symbols of the section, all of them, with a string table that ends with a zero byte |
| `parse_verdef` | [parse_verdef_ok](../verification/aeneas/DsoVerdef.lean) | It follows the chain of records to its end. An index has the name of the last record with it |
| `parse_versym` | [parse_versym_ok](../verification/aeneas/DsoVersym.lean) | An entry for each two bytes of the section, which is the number there |

**Left out**: `LibraryClaim` says nothing about a library whose hash table misses one of its definitions. Among 686 system libraries of Ubuntu 24.04 these are
`libpycrypto.so` and `libpyssl.so`. Someone renamed their version markers to `OPENTCL_3.0.0` and `OPENTCL_3.2.0` after the link, and the table keeps the
hashes of the old names. The loader does not find these names either.

**Proved** for a name that no object defines. [first_provider](../verification/aeneas/DsoProvider.lean): if Bald's parser has read each library of a list under the conditions of `sound`,
`first_definition` takes the first library in which the reference has a supplier for the name (`SharedFile.supplier`), and its record is about that symbol. If it finds none, no library has one.
There is one other case: the record is the definition of a version of that file, and the reference leaves those out (`Marks`). A name that is none of `file.versions` rules it out. The theorem holds for names without `@@` that the layout does not
give itself (`Outlook.supplied`), and for any order of the list. Stream 122 joins it with `Request.Chooses.provider`.

**The assumptions below don't contradict each other.** [claim_holds](../verification/aeneas/DsoModel.lean) proves the claim in a world where all of them hold: the functions outside
of the translation do there what the assumptions say. The claim uses a 64-bit host.

[The extraction script](../scripts/check-crates-aeneas.py) adds a tag to each concrete `Zeroable` instance in the
dynamic and object readers. It checks the printed type against the instance owner and rejects duplicate or missing
tags. [DsoModel](../verification/aeneas/DsoModel.lean) and [ObjectModel](../verification/aeneas/ObjectModel.lean)
check both the type and the tag from the generated `AnyBitPattern` instance. This permits distinct reads of equal-sized
records without a type separation premise. For `size_of`, [RecordSize.unique](../verification/aeneas/RecordSize.lean)
uses the number of values in a record to determine its byte size.

**None of the theorems is empty.** [DsoWitness](../verification/aeneas/DsoWitness.lean) has a library of 392 bytes with one symbol. It is `intact` and `tidy`, the reference reads it, and in that world
Bald's parser accepts it, both read the same (`sample_read`), and `first_definition` finds the symbol (`sample_found`). A second library of 488 bytes also has a `.gnu.hash`
section. Whatever table the parser reads from it leads to its definition, in every world with the GNU hash (`tabled_covers`), and both linkers read the same from it (`tabled_read`).
It is not proved that the parser takes this table and not the map of names, which is always allowed.

**Assumed**
- `Cells`, for code that fills memory behind a shared reference: `Source::record` returns what its closure makes for each symbol, if the library has a slot for each (`Made`, which
  the parser's proof shows). `Records::get` would panic past the last slot. Also, a cell holds a map or none, and
  `get_or_init` returns the map that is there or else the one that its closure makes. Both closures give the same result for each caller. Tests with
  several threads cover the two modules, also under Miri. `Cells` also says that an `Arc` gives its value, that a new map is empty, and that
  the option that reports each built map is off.
  Another thread can fill a cell between two lookups. The theorems hold for every `content`, so for the cell before and after, and a lookup
  has the same answer for both ([get_ok](../verification/aeneas/DsoLookup.lean)).
- `Allocates` and `held`: a new cell is empty, and copies in the arena of the link have the same values.
- `Joins`: `retain` keeps the bytes that it gets, and `join_runs` puts the keys and symbols of all runs behind each other.
- `Concats`: `concat` puts slices of bytes behind each other.
- `Arena`: `with_arena` runs its function on some arena, and `slice` fills a table with the value that it gets.
- `Covers`: the library's hash table leads to each visible definition, and Bald's `gnu_hash` returns a value for each name. The claim calls this `tables`.
- `Host`: Bald runs on a 64-bit computer, and `nul_len` finds the first zero byte.
- `Casts` and `DefinedLayouts`: rustc gives the version records the layout of the C structures, and `bytemuck` casts bytes to them only
  if they hold whole records. The host is little-endian. For the needed versions, `Placed` also says that a cast at a multiple of 4 in the file succeeds.
- `Returning`, only for `complete`: the calls outside of the translation return. [claim-stages.md](claim-stages.md#shared-libraries-as-inputs) lists them.

**Proved** for `Definitions::keys` ([keys_ok](../verification/aeneas/DsoListedKeys.lean)), which stream 122 needs: for a library as the parser returns it, the
names come in the order of the parser's list, if `Source::exact` says that no name has two definitions. Otherwise they come once each in some order (`map_keys`). `Read.rows` says what the list holds.

## Stream 123: slots

Prove that Bald's own Rust gives each relocation the GOT word, PLT entry, copy or dynamic relocation that the claim about whole links asks for, in
every kind of x86-64 output. Stream 86 proves which notes the scan of a file makes. This stream goes on from there.

**Proved**, with both settings of overflow checks. [The notes](aeneas.md#small-crates-from-one-catalog) name the theorems:
- The result of a file keeps every note of its scan, at its first use.
- The table of the GOT has exactly the words that all files of a link ask for, one slot for each, in order and without gaps or overlap (`link_merged`).
- An import has the bit of a use if and only if some file uses it so, and the slot that it gets serves all its uses. It enters the tables that its
  slot needs. This is about the tables of the whole link, however the threads share the work (`tables`).
- Each IFUNC that is used has a slot. In GNU mode, names with one resolver share it, also the name that only its file knows. In a program, all of them
  have the stub as their address, or none has, whichever files use them. In LLD mode the names of an IFUNC share
  one slot if the stub of one of them is its address (`one_slot_lld`).
- The flags of a global say what its definition is. A 64-bit address gets a record of the loader exactly if the loader chooses the definition or the
  address moves.
- A word with a 64-bit address loses its place in the list for the loader only if its section loads nothing, its
  target isn't in the output, or the target is a thread-local variable of the link itself.
- Names of one address in a library share one copy, which is large enough for all of them and gets one record.
- `.got` and the sections for the PLT and for IFUNCs have the size of their tables, and making them changes no other section.
- The room of each copy lies in its section, aligned and behind what was there, and no two rooms overlap.

**Not vacuous.** A small link meets all assumptions at once, and Bald's code returns for it, for the theorems about the sections of the GOT, the PLT and the
IFUNCs, about rooms and records of copies and the records of thread-local words ([LayoutWitness](../verification/aeneas/LayoutWitness.lean)), the tables of imports
([ImportWitness](../verification/aeneas/ImportWitness.lean), [AnswersWitness](../verification/aeneas/AnswersWitness.lean)), the flags of a global ([FlagWitness](../verification/aeneas/FlagWitness.lean)), the
words that the loader fills ([FilledWitness](../verification/aeneas/FilledWitness.lean)) and the names of an IFUNC
([OriginWitness](../verification/aeneas/OriginWitness.lean)), and what a file adds to the GOT if it loads the address of an IFUNC
([MergeWitness](../verification/aeneas/MergeWitness.lean)). Two files that load the same addresses share their words ([GotLinkWitness](../verification/aeneas/GotLinkWitness.lean)). Of five words of one file, each step
leaves out those that it should ([SiteWitness](../verification/aeneas/SiteWitness.lean)). For the table of all files, two objects use an IFUNC under two names, and the code of one computes its address
([SharesWitness](../verification/aeneas/SharesWitness.lean)). Two names of one origin, each with a slot, get one
([SlotUnionWitness](../verification/aeneas/SlotUnionWitness.lean)).

Since 2026-12-30 each audited theorem of this stream has an example in its own entry, except `scans_of_tables` of the relocation scan, which is about all stages before it.
[ThreadFile](../verification/aeneas/ThreadFile.lean) is a small library that the Lean linker opens, with every kind of word for thread-local variables and a stub for an IFUNC. The examples about such
words and stubs use it. Writing them showed that `program_section` and `program_served` left out most relocations of a program: for a symbol of the image, `Asked.own` demanded that it is thread-local,
whatever the type of the relocation. It demands this now only for the types that are about thread-local variables, as Bald does.

**IFUNC allocation and coverage.** [IfuncProjection](../verification/aeneas/IfuncProjection.lean) projects the translated table into
[IfuncCanonical](../verification/IfuncCanonical.lean). Its global pass models the lazy definition index, including the owner test in LLD
mode and the last insertion in the supplied set order. The script stack terminates even with cycles. It preserves earlier canonical
slots and reaches exactly the IFUNC children of canonical globals, transitively. The key vector stays fixed. A replaced slot may still
have a physical entry. [Controls](../verification/IfuncCanonicalCases.lean) include conflicting seeds in either order.
[IfuncClaim](../verification/IfuncClaim.lean) takes the result to `Slots.Claim` for a total projection of completed tables.
It proves the indirect branch, branch-from-table, relative and from-table cases, including the instruction test that distinguishes a
call from an address. It requires coverage of requests, canonical reachability for addresses, agreement on resolver coordinates
and service for other relocation rules. An accepted PC32 and PLT32 pair meets `Enough`. Removing its canonical bit loses the address.

**Assumed**
- The projection from Rust into the global walk preserves definitions, ownership, feature bits, script edges and iteration order.
  Each propagating edge preserves the resolver place. The initial canonical names have slots. The name numbering, caller's ranking
  and successful collection remain inputs. The pinned translator rejects borrowing the mutable file-global slices through the
  shared resolution. [IfuncAssign](../verification/aeneas/IfuncAssign.lean) checks the actual slot and flag update used by both passes.
- `collect` calls the functions above. For IFUNCs and the GOT, its steps are functions of their own (`stubs::gather`, `stubs::share_marked` and `got::merge_files`), with theorems about
  all files of a link. Not translated yet: `merge_all_global_addresses`,
  which fills the GOT of very large links in parallel.
- Stream 86's `file_noted` says that the notes of a file hold all that its relocations ask for. It is about another translation of `Demands` than `finished`, which says what the result
  of the scan keeps. That both hold the same lists is assumed until stream 75 joins the two.
- The reader of a file notes whether it has a thread-local symbol (`features` in `skipped`).
- `classify` and `tls_globals` run in parallel as rayon does in [ParModel](../verification/aeneas/ParModel.lean).
- `Room`: the GOT is smaller than 2^64 bytes and has fewer than 2^32 - 1 words. A file's lists take at most half of the address space.
- The flags of the globals cover all of them (`flagged` in `link_merged`). `canonicalize` clears the flag of an IFUNC whose stub is its address, and a copy or
  PLT entry sets the flag for a moving address (`Settled` in `LoaderWords`).
- What a copied name stands for in its library (`copied_object`).
- The output sections are complete before the tables: every bound name has a section of this name (`Names`), and no INSERT script adds descriptions.

**Next**

Work on this stream paused on 2026-12-30, with no proof half done on `main`. `link_enough` joins the scans of all files with the tables of the link, and says
[what is still assumed](claim-stages.md#slots). Bald's own tables aren't connected to it yet. In this order comes next:
1. **`Filed` from Bald's tables**, part by part. Scan and tables are translated apart, so each has its own types for the same things. The branch `claude/stream-152-tables` has drafts, which
   compile but have no example yet and are in no catalog:
   - `SlotNotes.lean` says in plain types what a file notes, and when the tables of a link hold it (`Held`). `ScanPlain.lean` derives `Filed` from that (`filed_of`).
   - `SlotWords.lean`: the words of the GOT that `link_merged` gives, with the slots of the IFUNCs, are all that the files ask for (`words_held`). It takes as given that an IFUNC which
     `merge_files` leaves out has a slot.
   - Not begun: calls and fixed addresses from `tables`, IFUNCs from `afterAliases`, and the words for the loader. `RecoveredDirect` is an outcome in `ImportKinds` where the loader fills a
     field in place of a copy. `Filed` asks for a fixed address there, so it needs another case.
2. The rows of `.eh_frame`, from `frame_notes`.
3. An example for `scans_of_tables`, the last theorem of this stream in [without-example.tsv](../verification/aeneas/without-example.tsv). It needs files on which all stages before the scan agree.
4. Connect the Rust owner and alias walks to the canonicalization model, and prove the parallel ways: `merge_all_global_addresses_in` and `dense_imports`.
5. That the tables of slots have as many entries as their sections have room for.
6. `Slots.Claim` of stream 120: `Matched` from the stages of objects and names, and that Bald refuses no link that the reference accepts.

## Stream 122: selection

Prove [`Chosen.Claim`](claim-stages.md#selection) for every kind of x86-64 output: Bald loads the same objects and libraries as the Lean linker, chooses the same
definitions, versions, visibility and exports, and the sections that it keeps are closed under references. Streams 80 to 82 have the archives, the names
that objects define, and the marking of sections.

**Proved** about the Lean linker: a name that neither a script nor an object defines comes from the first loaded library that has it, and there from the first symbol that
answers to it (`Request.Chooses.provider` in [SystemLinkProviderProofs](../verification/SystemLinkProviderProofs.lean)).

**Proved** about Bald, for every kind of x86-64 output: an ordinary name that no object defines gets the definition that the libraries offer if it has default visibility,
and otherwise none (`all_linked` in [LinkedNames](../verification/aeneas/LinkedNames.lean)). In a real link in GNU mode, that is what
`FirstDefinitions::get` found for the name (`real_linked` in [LinkLibraries](../verification/aeneas/LinkLibraries.lean)). `first_definition` finds the first library in its list whose symbols answer to
the name (`first_answer` in [DsoFirst](../verification/aeneas/DsoFirst.lean)), if the parser has read each of them as `definition_ok` of stream 121 asks. The same
holds for `FirstDefinitions::get`, which passes on all libraries with their places in the list (`first_library` in
[FirstLibrary](../verification/aeneas/FirstLibrary.lean)). The two are joined: [both linkers take a name from the same library](claim-stages.md#definitions-in-libraries) (`same_library`). This includes [the index](claim-stages.md#definitions-in-libraries) that Bald builds from 2^21 questions on (`index_same`).

**Proved** about Bald, in GNU and LLD mode and for every kind of output: after the walk over the objects, each name has the visibility that the Lean linker notes for it
(`noted_exact` in [WalkNoted](../verification/aeneas/WalkNoted.lean)). It is the strictest that any symbol of the name asks for, in whichever order the files come
(`walk_visible` and, for Bald's own table, `region_visible` in [WalkVisible](../verification/aeneas/WalkVisible.lean)), except that in GNU mode with
`--allow-multiple-definition` neither linker listens to a strong definition that loses, GNU unique or not. The theorem takes the objects as `ReadAll` of stream 148 does. It is about names
without a version, and links without `--wrap`. With `--allow-multiple-definition` in GNU mode it also assumes that Bald has the files in the
order in which the Lean linker loads them (`Loads.rising`), and that no script or `--defsym` assigns the name. In 697 random links Bald gave names the visibility that GNU ld does. With `--exclude-libs` it is about the names that stay visible.

The steps after the walk leave the visibility of names with a definition alone (`settled_visible` in [SettledVisible](../verification/aeneas/SettledVisible.lean) and `leaves` in
[BindVisible](../verification/aeneas/BindVisible.lean)). So a name that has a definition in the finished table, from an object, `--defsym NAME=NUMBER` or GNU ld's bounds such as `_end`, has the visibility that
the Lean linker notes (`visible_exact`). Then the claim's condition "visibility" holds if objects define all exported names (`shown_open` in [SelectionVisible](../verification/SelectionVisible.lean)).
`visible_exact` assumes that the optional steps change nothing (`Idle` of stream 148), so it is about links without a linker script, versions, `--just-symbols`, `--defsym NAME=SYMBOL` and libraries for which Bald adds
names, such as `__executable_start`. It also assumes that `bind` of `resolve_finish` runs `bind_all` and does nothing else to ranks and visibilities (`Runs`), and that the table after the walks has their visibilities.
Open are also the names that `bind` defines, such as `__start_x`.
Which definition wins is with stream 148, and what a version script matches with 140.

After `--as-needed`, an import in GNU mode stays with its library if that one is left, and otherwise goes to the first one left that has the name. If those left are in the
order of the list, that is the first of them that has it in both cases (`reselected` and `settled` in [RetainedLibrary](../verification/aeneas/RetainedLibrary.lean)). If a
group loads them in another order, `effective_dynamic` asks `first_definition` in that order. That caller does not translate.

**What Aeneas says** about Bald's functions for libraries, versions and exports, on 2026-12-25 with the pin 6cd9c977. Lean has not checked these translations yet.

| Condition | Translate | Rejected |
| --- | --- | --- |
| Definitions in libraries | `bind` in `bald-resolve-bind-undefined` (proved), `FirstDefinitions::get`, `FirstDefinitions::new`, `first_definition` | None |
| Libraries kept with `--as-needed` | [See below](#which-libraries-stay-with---as-needed), measured again on 2026-12-30 | |
| Versions | `Pattern::parse` and `Pattern::matches` in `bald-symbol-pattern` (proved), `classify`, `classify_versioned` and `classify_with` in `bald-version-script` (tried again on 2026-12-30), `indexed` if the pattern matcher stays opaque, both functions of `bald-version-script-scope` | The parser's `node`, `split_symver`, `fold_versions` |
| Exports | `scan_exports`, `exported_spelling` | `scan_prepare`, `lookup_export`, `preemptible_export_general`, and `export_candidate_names`, which needs `Definitions::keys`. The next pin translates that |

`select_needed` was tried without the types of other crates, so part of its errors may come from that. `fold_versions` was tried again on 2026-12-30: Aeneas (e9982048) used more than 5 GB for it and was stopped.
Bald calls it only if a file has a name with `@`, or for `--defsym`, `--just-symbols` and similar (`may_version` in [bald-resolve-run](../crates/bald-resolve-run/src/lib.rs)). The same holds for
`simple` in `bald-resolve-dso-commons`, about tentative storage that meets a library's definition. [Stream 148](#elf-winners-common-and-comdat-groups) has that crate now.

**Links where the claim was false.** A library in the link defines a name that the linker can make itself. Stream 143 linked 23 such names in 4,488 small links of all kinds, and compared Bald and GNU ld with the claim:
- `end`, `edata`, `etext`, `_etext`, `__etext`, `__executable_start`, `__start_x` and `__stop_x`: the file exports the linker's own ones with the type and size of the library's variable. The claim allows this (`lends`).
- `__rela_iplt_start` and `__rela_iplt_end`: a program with a loader has no list between them, and can use one without the other. The claim then gives both the same address (`Places.paired`).
- No difference for `__tdata_start`, `__GNU_EH_FRAME_HDR` and the bounds of the constructor arrays.
- SHF_LINK_ORDER sections whose owner lost its COMDAT group: all linkers drop them, and in 360 links the claim agrees.

In `system_link_meaning.py`, `limits` and `other_kinds` keep links of each sort. What stays refused, or differs on purpose:
- The library defines `__ehdr_start`: GNU ld takes the library's, but LLD, Bald and the Lean linker their own.
- A library refers to a name that the linker hides. Bald and the Lean linker refuse the link. GNU ld makes a program that doesn't start.

**Next**
1. Replace `SameGlobal` in [ImportedLibraries](../verification/aeneas/ImportedLibraries.lean) by types that both entries share, once stream 75 has them.
2. Visibility (131): `Runs` for the real `bind`. The function that it calls, `bald_resolve_bind_undefined::classify`, translates
   whole since the pin e9982048, so this can now be proved from its body. Then `settled_steady` without `Idle`: the other steps only have to keep visibilities, not leave the table alone. Then the names that `bind` defines. For exported names that no object defines, `shown_open` needs more cases.
3. Version scripts (131): that `VersionScript::classify_with` in [bald-version-script](../crates/bald-version-script/src/lib.rs) decides as `VersionScript.select` of the Lean linker does. Nothing is proved about it yet,
   but since the pin e9982048 it translates whole, with `classify` and `classify_versioned`. Assume that `ExactIndex::get` finds the first node that lists a name, and that `Wildcards::matches` says whether one of a node's
   patterns matches (the patterns themselves are `Settings.Patterns`). Then compare the two on lists: the Lean linker has the rules of all nodes in order, global ones first in each node.
   Stream 140 leaves this to 131 and has the statement for one pattern (`pattern_exact` in SymbolPatternRead), in terms of `VersionPattern.test`.
   `Wildcards::matches` tells a bare `*` apart, which ranks last. [VersionRuleProofs](../verification/aeneas/VersionRuleProofs.lean) has the choice in `decision.rs`.
4. Names with versions (131): `split_symver` and `fold_versions`. Aeneas doesn't get through `fold_versions`, see above.
5. [Which libraries stay with `--as-needed`](#which-libraries-stay-with---as-needed), then exports. The session of stream 141 has these two.

### Which libraries stay with `--as-needed`

In GNU mode. The Lean linker keeps a library exactly if there is a reason for it when its turn comes (`Choosing.admitted` in [SystemLinkLibraryProofs](../verification/SystemLinkLibraryProofs.lean)): the command names it without
`--as-needed`, it defines a name that a file so far needs and none has, or it has data for tentative storage. A name that only other libraries need doesn't count if the loader finds this one through the others.

**Now:** paused on 2026-12-30. Steps 1 and 3 are proved and on `main`, and nothing waits on a branch. Next is step 2, which needs two functions that Aeneas doesn't translate yet. Step 4 needs nothing else, and exports come after step 5.

Bald binds all names first. Then `select_needed` in [`selection.rs`](../crates/bald-layout-dyn-select/src/selection.rs) goes through the libraries again and keeps in `DemandState` what is needed at that point. To prove, in this order:

1. Done: what one event does to the demand for a name, `apply_regular_event` ([WantedNames](../verification/aeneas/WantedNames.lean)). It changes what is known of its own name only: whether a file defines it, whether strongly, and what still asks for it.
   Whether a kept library provides the name is a premise until step 2.
   Comparing the two rules showed a mistake of Bald's, now corrected: tentative storage counted as supplied if any kept library has data for it, not only the one whose definition is in force. With `libf.so libd.so common.o --as-needed libe.so`,
   where `libf.so` has the name as a function, Bald left `libe.so` out, unlike GNU ld and the Lean linker.
2. What keeping a library does: `retain_direct_dso` and `mark_available_dsos` translate. `is_provided` doesn't: Aeneas stops with an internal error where a returned closure holds another one whose type has a lifetime, as in `Definitions::provides`.
   `keep_library` stops at the same place, perhaps for the same reason, and asks in parallel. Stream 157 has a small program for the first.
   `record_strong_references` and `apply_definitions_before` need the type `Global` of `bald-resolve-types`, but nothing else stops them so far.
3. Done: that Bald's facts about a name after some files are what the Lean linker's table says of it, so that both want the same libraries (`serves_iff` in [SystemLinkWanted](../verification/SystemLinkWanted.lean)). An object that wants a name hidden or
   protected counts as one that defines it. A link must have each name at most once in a library. The theorem is about Lean definitions: `Known.arrive` for an event, which [WantedRule](../verification/aeneas/WantedRule.lean) ties to the Rust of step 1,
   `Known.keep` for a library, which step 2 has to prove of the Rust, and `events` for what a file does, which step 4 has to prove.
4. That the events are those of the files, in their order: `collect_initial_demands`, and the history of tentative and weak definitions.
5. The walk around it all, with groups that repeat: `walk_occurrences`, `groups::walk` and `required` in [`bald-dso-group-rescan`](../crates/bald-dso-group-rescan/src/lib.rs). Aeneas rejects `apply_regular_before` ("enumerations with several
   variants"), for which stream 157 has a small program, and a loop of `walk_occurrences` ("projected shared borrow"), which hasn't been made smaller yet.
   One difference is known: with `--as-needed --start-group libB.so libC.so libA.so --end-group`, where `libA.so` needs `libB.so` and that needs `libC.so`, GNU ld and the Lean linker keep `libC.so` if `libA.so` uses a name of it. Bald leaves it out,
   since `libA.so` makes `libB.so` available in the first round. In GNU ld a library that is left out only passes on what a library in front of it asks for (`SharedFile.named`). The loader finds the library in both cases.

## Stream 119: a short description of a correct program

An auditor should have to read as little as possible. [Stream 118](#stream-118-the-claim-for-every-elf-output) describes a correct
output in detail: headers, tables and fields. This stream writes a much shorter description of what the output means once it is loaded,
and proves that the detailed one implies it. Then an auditor reads only the short one, the top theorem and the assumptions:

1. Bald's Rust meets the detailed description (streams 79 to 90, and those that 118 proposes).
2. The detailed description implies the short one (this stream).

**Now:** [the short description](short-program.md) covers static x86-64 programs, also as PIEs, from the words of the command. It accepts files of
GNU ld, LLD, Bald and the Lean linker, refuses damaged ones, and its model of the kernel agrees with real processes. It reaches 1,084 lines.
It is proved that it reads objects and selects files as the Lean linker does ([details](short-program.md#what-is-proved)).
For static programs, also as PIEs, it is proved that the detailed description implies it, from the choice of the files on
([Short.links](short-program.md#the-output-file)). The checker tests all conditions of the proof that are about a file or its inputs.
A checker that also reads the command by the short rules is proved sound without any premise (`verdict_sound`).
The proof found gaps in the detailed description, such as two copies of one string, segments that share a page, headers that were not tied to the bytes of the file, and instructions in a PIE that are only right at one address. The
[conditions](link-claim.md#what-a-file-has-to-mean) say more now, and for each addition the tests have a file that only it refuses.
Kevin Heavey has seen its plain words and wants the full version in this form.

[Programs with a loader and shared libraries](short-dynamic.md) are described too, with a model of the dynamic loader. The whole reaches 1,544 lines. It is tested in the same way, with real processes,
damaged files and random links. The proof that the detailed description implies it [has begun](short-dynamic.md): both read tables, entries, names, versions, version scripts, libraries and hash tables alike, what the
loader writes into each word is proved, and so are the conditions on the loader's tables and much of what the file asks the loader for. It found a fault in Bald: names of one
indirect function with different addresses, in static Rust programs. It also found [several in GNU ld and LLD](short-dynamic.md#differences-between-linkers).

**Next**, in this order:
- **The command.** `asked_correct` leads from the program that a command asks for to the short description, if `agrees` holds for the command. The top theorem about Bald can ask for
  `agrees` next to `Covers`, which a program can test.
- **Static programs.** [LLD archive selection](short-program.md#lld-archive-selection) is proved for ordinary static inputs, including `-u` and groups.
  Extend this to `--wrap` and `--defsym`, then `--icf`.
  Test the replacements for APX instructions, which need a newer assembler.
- **Output with a loader.** Patterns in quotes, brackets and `extern "C++"` in version scripts, and a dynamic list together with `-Bsymbolic`. Until then no file is right for such a command.
  By LLD's rules (`--flavor ld.lld`), the order in which LLD reads the names of one library [is missing](short-dynamic.md#differences-between-linkers).
  Check the search for a placement and the clauses against more real programs.
- **Proofs.** Prove that the detailed description implies the short one for the other kinds of output: programs with a loader and shared libraries. [Requests.names](../verification/ShortLoaderConditionProofs.lean) follows from the settled names and [tested conditions](short-dynamic.md#what-the-proof-assumes).
  Cover the remaining exports including selection and honesty, then copies and runs.
  Then prove that it is strict: two outputs that meet it for one command load as equivalent programs, up to [what it leaves open](short-program.md#what-it-leaves-open).
  Prove [ShortCheck](../verification/ShortCheck.lean) sound as far as the tests need it.
- **Formats.** Where the description needs a table's contents, say which bytes encode the table instead of how to parse them, and
  prove that the parser reads them back.
- **Last:** placement scripts, `-r` and other machines. Until then the description says that it doesn't cover them.

Count the lines that it reaches with [ClaimSize](../verification/ClaimSize.lean) after each change, and stay below 4,000.

The detailed description for all kinds says that no two segments share a page (`pages`), since the kernel maps whole pages. `Meets`, for
freestanding programs, only separates their bytes.

118 owns the detailed description. Agree on the names that both use, and tell 118 when a proof here needs a fact that is missing there.
Prove nothing about Bald's Rust here, and don't change `BaldStages` or `BaldJoin`.

**Done when** the detailed claim implies the short one for every kind of output that 118 covers, the tests pass on files of all three linkers, and the
guide for auditors starts from the short one.

## Stream 158: the short description of dynamic output

Prove that the detailed description ([`Means`](link-claim.md#what-a-file-has-to-mean)) implies [the short one](short-dynamic.md) for programs with a loader
and for shared libraries, as [`Short.links`](short-program.md#the-output-file) does for programs without one. This finishes a part of
[stream 119](#stream-119-a-short-description-of-a-correct-program), whose rules apply here too.

`Requests`, `Orders`, `Exports` and the copied variables are proved for a file (`requests_`, `orders_checked`, `exports_checked`, `copied_`). What they assume besides `Means`
[can be tested](short-dynamic.md#what-the-proof-assumes), and `ShortLoaderExample`, `ShortExportExample` and `ShortCopyExample` meet all of it. Left are:

1. `Starts` and `late` for a file with a loader, then the step to `runs`, and one theorem that joins all parts for a whole file. The layout is there for files with a loader too (`LaidCase.laidout`). The proofs about references
   (`ShortNameProofs` to `ShortFileProofs`) are for programs without a loader (`Alone`). They need `Loaded` instead, and `bound` for the names that the loader finds.
2. Fewer tests, where a proof is within reach: which definition wins in a link with libraries. `owner_same` and `joined` have this for links without libraries. The search goes by the same rules if
   no library has the name of a COMMON variable.
3. The step from the words of a command, as `asked_correct` has it for programs without a loader. LLD's rules after GNU ld's.
4. `--exclude-libs` in the short rules, after `runs`. [The list of files that the tests leave out](short-dynamic.md#what-the-proof-assumes) has the other reasons.

**Paused on 30 December 2026** with these left. Next would be `runs`. Two things to know:
- What `exports_checked` and `copied_` assume about definitions is only tested on each file: both descriptions chose the same ones, and export the same ones. So a change of the rule about COMMON
  storage doesn't break these proofs.
- `Object.fills` and `replacer` say that only a global variable of a library takes the place of COMMON storage. GNU ld and Bald also take a weak one without a version, if the library was read before any storage
  for the name and code that stays reaches the name without the GOT. The Lean linker does the same since 2026-12-30 (`Fate.lent`, [the rule](claim-stages.md#selection)). The short description still has to follow, with tests in `replaced_storage`. Until then it refuses right files of such links (GNU ld's rules only; `storage_and_weak_variables` in link_mode_differences.py will have them). The rule for `replacer`: the library is the first that offers the plain name and is read before every object with such storage; the variable has no version and is no function, ifunc or thread-local; the name has default visibility in all objects; and a section that stays after `--gc-sections` has a PC8/16/32/64, 64 or 8/16/32/32S relocation to it and isn't writable. Relocations count as the object has them. The copy's size is that of the storage (GNU ld, Bald) or the larger of the two (the Lean linker).

If the proof shows that the detailed description accepts a file that doesn't run, repair the description, with a file in the tests that only the
new condition refuses, and tell the streams whose proofs about Bald rest on it. If a premise stays, a checker has to be able to test it on a file, and the document says why
usual files meet it. Each theorem needs an example that meets its premises.

**Done when** a file that means what a command asks for is proved to meet the short description, for every kind of x86-64 output that the claim covers.

## Stream 129: the limits of the reference

The claim about whole links leaves out what `System.beyond` lists. This stream removes the entries where GNU ld and Bald agree, and looks for
more differences with real programs and random links.

**Done so far.** The reference follows GNU ld in GNU mode and LLD in LLD mode
[for all that stream 118 listed](system-link.md#comparing-other-linkers). The larger survey (`link_reference_covered.py --larger`)
has 127 links that GNU ld accepts, in C, C++, Rust and Go, also with sanitizers, OpenMP and musl, and the claim covers all of them. In the random links,
which now use 25 more options, every file of the reference and of Bald is right. Seeds from 3,000,000 on also have sections that linkers
treat in a special way: `__start_x`, init arrays, retained and link-ordered sections, notes, and names of the layout, some hidden.
Seeds from 4,000,000 on have tables for stack traces, too.

**What stays in `System.beyond`**
- **Bald goes back to an archive** for a name that is still open at the end, as LLD does. It can then load a member with a second strong definition
  and refuse a link that GNU ld accepts. That takes a program, an archive in front of the object that needs it, a reference that only code
  dropped by `--gc-sections` makes, and a member that also defines a name of another object. No link of either survey goes back.
- **Weak, tentative and strong definitions of one name.** GNU ld searches a group again only if a new name is missing.
- **A global definition in a `.debug_*.dwo` section** with SHF_EXCLUDE. Bald doesn't look for these, because every object of `-gsplit-dwarf=single`
  has such sections. No compiler defines a symbol there.
- **Patterns in `extern "C++"`** in a version script or dynamic list (stream 117), until somebody proves
  that [CppDemangle](../verification/CppDemangle.lean) writes the text that the ABI describes.
- **An optional name in data and in the GOT of a program at a fixed address.** GNU ld, LLD and Bald put zero into the word of data, although the loader looks for the
  name for the GOT entry or the call. If a library that is loaded later has it, the program sees two answers. The claim wants one. It is left out rather than allowed, because
  no link of the surveys has it, and a weaker condition would be harder to read.

Tables for stack traces (`.sframe`) are covered now: `traceable` in [Means](../verification/SystemLinkMeaning.lean) says what the joined table has to tell
about each function. What it says about the PLT is not checked, only that it is not about other code.
[The stage `traces`](claim-stages.md#stack-traces) is proved for `bald-sframe`: 16 planted faults, all in what the proof reads.
Since 2026-12-30 that includes objects whose rows overlap. The claim asked for a table that no linker can write for them. Bald's order of rows for one address was wrong, too: an empty
function could hide the one behind it.

**Links with a placement script are outside the general claim today** (`Covers`). `Means` alone doesn't fit them: scripts decide about RELRO, `_end` and its relatives, the order of
constructors and which sections share a page. [A statement of its own](link-claim.md#with-a-linker-script) says what a script asks of a file. The checker finds that all files of Bald and
of the reference meet it in thousands of random links. No theorem about Bald uses it yet.

**Next**
- `--defsym` for the name of a tentative definition, which the reference refuses. Compilers make none without `-fcommon`.
- With `--as-needed`, the reference names a library that defines `n` of `--defsym x=n`. GNU ld and Bald leave it out if nothing else needs it.
- Names that a script itself reads: the reference asks for them from the start, GNU ld where `-T` stands.
- Extend [the MEMORY, PHDRS, AT and fill checks](link-claim.md#with-a-linker-script) to more segment kinds and to padding among merged constants. [The kernel example](../verification/SystemLinkMeaningScriptExample.lean) uses a section made entirely by the script.
- More random links with options that change the layout, and more kinds of real programs.
- In 3,000 further random links (seeds from 100,000, 3,100,000 and 4,100,000 on), all files of Bald and of the reference are right. The checker has no
  answer for two files of GNU ld: one doesn't export `_edata`, which an `--as-needed` library that it dropped defines, too (3100386), and one has an
  empty entry in its PLT (3100724).

### Faults in Bald that this stream found

All were in GNU mode, and are fixed with tests in [exports_of_moving_and_static_programs](../crates/bald/tests/elf_dynamic_links/exports_of_moving_and_static_programs.rs)
and `bald-section-class`:

- A program at a fixed address read the wrong thread-local variable if `--as-needed` dropped its only libraries and it exported the variable.
- `--defsym g=v+8` in an image that moves gave `g` the wrong address for data words and for other modules, as with GNU ld. [Bald now differs on purpose](compatibility.md#dynamic-linking-and-symbols).
- A definition in an excluded section named `.debug_*` counted as a real one.
- With a linker script, Bald left the tables for stack traces of the objects one after another, so readers only saw the first, and no program header named it. Without
  a script it joined them. Tests: `a_script_joins_the_tables_too`.
- With `-u NAME`, which [needs an `--as-needed` library that defines the name](compatibility.md) on purpose, Bald passed over a library in front
  of the first object, and loaded other archive members than with an object that refers to the name. Tests: `a_request_acts_as_an_object_before_all_other_inputs_would`.
- With a script that places `.dynamic`, `_DYNAMIC` had an address in a program without such a table, after `--as-needed` dropped its only library. Tests:
  `a_static_program_has_no_dynamic_table_even_if_the_script_places_one`.

## Stream 130: proofs that survive edits

The control proofs (`check-aeneas.sh --control`) and a few relatives copy the compiled code of functions, with the numbers of
its blocks and locals, and compare digests. Nearly any edit of such a function breaks them. In the week before 2026-12-24,
99 commits updated [the digests](../verification/aeneas/control/control.sha256), 72 of them without any change to Rust. The equivalence claim does not
use these proofs.

**Done so far:** 89 digests are left of 121 on 24 December. [The table](control-proofs.md) says for each check what it protects, how often it broke and what replaced
it: the readers of a symbol's size, the kinds of links, publication and roll back, how shards number their symbols, and the retries of the archive selection.
`CallPaths` checks calls by name. [The catalog guide](aeneas.md#which-proofs-a-change-can-break) explains how to identify the proofs an edit can break.

**Next:** what is left in the table, first the placement of input sections (`MergePacking`, `MergeLookup`), the merge tables (`Shard*`), then the relocation scan and the
parallel path for globals:
- Delete a check if a newer theorem or check covers it, that is, if that also rejects the faults that the old proof rejects.
- Otherwise prove what the function does, if it translates now. If it does not, check its calls by name, as
  [for the driver](aeneas.md#the-elf-driver) and [section GC](aeneas.md#calls-found-by-name).
- Give up no check without a replacement before Kevin Heavey has agreed.

**Done when** no proof depends on block numbers or digests of compiled code, apart from those that Kevin Heavey decided to keep,
and the scripts that renumber proofs are gone.

## Stream 120: stages for all kinds

Split [the claim](link-claim.md) into one statement for each stage of Bald, as `BaldStages` does for the older claim, and
prove that they give `SystemEquivalentIf`. [The statements](claim-stages.md) are listed with their tests.

- Write them in this order: shared libraries as inputs (121), slots (123), dynamic tables (124), layout (125), then the rest. Push each one as soon as it is
  tested on what Bald returns, so that its stream can start.
- Start from the present text of `Case.conditions`. A statement must not ask for the choices of the reference, such as its plan of slots, since `Means` doesn't.
- The owner of a stage should need only its own statement. Use the claims of 79 to 90 where they hold for every kind.
- One claim for all links, freestanding ones included. **Done** on 2026-12-26 ([details](claim-stages.md#freestanding-links)). A theorem that carries over what 79 to 90 proved in the words of the older claim is not begun.

**Three examples.** [One link](claim-stages.md#one-link-from-the-command-to-the-file) of two small objects is proved from the command to the output: the claim is about it, the Lean linker links it, the file meets `Means`, and
`driver_system` applies to it. It has no relocations, so many conditions hold there without saying much. [The second](claim-stages.md#a-link-with-a-library) calls a function of a library and has a GOT word and relocations for the loader.
[The third](claim-stages.md#a-shared-object) is a shared object with an export, a version, a constructor, thread-local data and `--gc-sections`. [All assumptions](claim-stages.md#a-driver-that-meets-all-assumptions) of the claim
about a driver hold together, but for made-up functions, not for Bald's.

**LLD mode.** [The claim](link-claim.md) now takes the invocation through `HandsFor`, `AsksSystemFor`, `ClashesFor`, the reference,
`join` and `driver_system`. The GNU specialization and `Means` stay in place. `Lazy.run_single` proves refusal for duplicates on either pass of lazy selection.
[The tests](../verification/system_link_modes.py) run options, selection, slots, contents, unwinding and the file check in both modes.
The strong, weak and COMMON archive cases of Stream 119 remain outside the claim under `System.overtaken` in both modes.
The proof for the reference and the conditional stage theorems leave the implementation proofs for Bald open.

**Next**
1. An example of a freestanding static link, and the audit and the last stage of the Lean linker for the second and the third link.
2. `Excused.large` excuses programs from 1 GiB on, but Bald links 2 GiB of `.bss`. A closer bound has to say which data a 32-bit distance must reach.
3. The Lean linker is right to refuse two unwind records for one function with `--eh-frame-hdr`, but calls it an internal error.

**Done when** each stage has a tested statement, and the join is proved from them.

## Stream 126: contents

Prove [`ContentsClaim`](claim-stages.md#contents) about Bald: every PLT entry and GOT word does what it is for, the loader's relocations name the right symbols, and each field of an
input section reaches its target, for every kind of x86-64 output.

**Proved:** a call through the PLT of x86-64 runs the function whose dynamic symbol its entry has, with and without IBT, also at the first call
([PltCalls](../verification/aeneas/PltCalls.lean), on top of `PltWriter` of 127). An example file meets all hypotheses of this theorem.
The same for one stub of an indirect function, if its word has the right relocation.

**Next**
1. That the file has the `R_X86_64_IRELATIVE` relocations. If the loader applies them (stream 151), `write_iplt` in `bald-output-dyn-relocs` puts one for each resolver after those
   of the PLT and changes no other byte, and the claim reads them from the file as it should ([LoaderIplt](../verification/aeneas/LoaderIplt.lean), `written`, `kept`, `listed`). This is about
   Bald's own loop, for x86-64, with the places of the sections given. [IpltRecords](../verification/aeneas/IpltRecords.lean) says what each does for its stub. Without a table for
   the PLT they go to `.rela.dyn` in the same way ([LoaderIfunc](../verification/aeneas/LoaderIfunc.lean), `written_dyn`, `kept_dyn`).
   For the relocations by name, `write_imports_and_ifuncs` writes `R_X86_64_GLOB_DAT` for each GOT word of a name that the loader finds, and `R_X86_64_COPY` for each copied variable and
   for each other name of it that needs one ([LoaderImports](../verification/aeneas/LoaderImports.lean), `by_name`; the claim reads them as meant, `LoaderRead`). [RelaTable](../verification/aeneas/RelaTable.lean) has a lemma for
   any such loop. Next, in `write_dynamic_impl`:
   `tls::write_impl` for thread-local entries (`TlsRecords` says what it should write, but [Aeneas refuses its array pattern](#stream-151-mach-o-fields)), `pie_file_relocations` and
   `non_pie_file_symbolic` for words of input sections, and that these writers follow each other without a gap. Then `Proper` of `LoaderRows` for all rows. Stream 149 has static programs (`write_iplt` in `bald-output-synthetic`) and proves that each resolver is that of an indirect function
   in an input.
2. The words of the GOT and their relocations (`bald-output-dyn-relocs`), and packed relocations (`bald-elf-relr`). `GotWords` already says what each way of filling
   a word needs. It is proved what Bald decides for thread-local variables (`GotEntries`) and which addresses in the file get a relocation (`GotRecords`), and that
   `got::write_relative` puts exactly these into the file as `R_X86_64_RELATIVE` ([GotRelative](../verification/aeneas/GotRelative.lean), `written`). The writer of the thread-local ones
   (`tls::write_impl`) waits for stream 157, since Aeneas refuses its array pattern. `TlsRecords` has the relocations of thread-local entries.
   [GotStores](../verification/aeneas/GotStores.lean) has the numbers that `got::write` in `bald-output-content-tables` stores, and joins them with `GotWords` for programs at a fixed address.
   [GotFilled](../verification/aeneas/GotFilled.lean) joins both parts, for thread-local entries of every kind of output and for addresses that move with the file, also by the packed table.
   [PackedSlots](../verification/aeneas/PackedSlots.lean) proves which words are in the packed table: those that move and have no other relocation. `write_relr` writes the table of
   the encoder into `.relr.dyn`, with padding behind it, and the claim's reader gets all addresses back ([LoaderPackedRead](../verification/aeneas/LoaderPackedRead.lean), `in_file`). Like glibc and
   musl, it skips words that are 1, also in a table with no address at all, and refuses other bitmaps without an address before them ([RelrLoaded](../verification/RelrLoaded.lean)). GNU ld and LLD also fill
   the rest of the table with such words. Next: `Packed` of `GotFilled` from this and from the list of addresses that `bald-relr-collect`
   gives the encoder. The loops that write the words are not translated.
   The quick way to write 64 or more addresses (`write_addresses`) isn't proved yet. A proof is on `claude/stream-146-got`: each word gets the number of its entry, and nothing else changes. But it was checked only against a
   translation corrected by hand. This and the rest of `got::write` [wait for the Aeneas fork](#stream-146-the-got-and-the-plt).
   That it writes nothing if the loader fills the whole table is right ([GotSpan](../verification/aeneas/GotSpan.lean)).
   Of the crates that call `got::write`, `bald-output-content-gate` only counts writes and hashes finished pieces, and `bald-output` maps the file and starts the writers.
   `bald-output-content` decides the order of the writers and copies the input sections, so it needs a proof that no later writer changes a word.
3. The fields of relocations. It is proved [what a section needs](claim-stages.md#contents), for unchanged and changed instructions, and
   that Bald writes the fields whose instruction stays (`FieldsWritten`), and right code where it does without a word of the GOT (`GotRight`) or uses a cheaper access to a
   thread-local variable (`ThreadWritten`). For whole sections, `All.right` of `SectionRight` gives `Case.holds` for what the loop over the relocations leaves. `program_section` of `WholeSection` does so from Bald's tables and the layout alone, for programs and shared libraries with plain fields, merged constants, calls, words for the loader, uses of the GOT, and all accesses to thread-local variables. By `program_decided` of `WholeStops`, a value that doesn't fit stops the link, except in fields of 8 and 16 bits. Next, by the session of
   [stream 135](#stream-135-fields-of-elf-sections): [what that still assumes](claim-stages.md#contents), which is mostly that Bald's tables have the right addresses (`Slots.Enough` of 123, places of 125); then sections that Bald
   relocates in parts, and references to discarded sections.
4. `write_x86_64` in `bald-output-dyn-tables` calls the proved writer of the PLT, and `write_iplt` in `bald-output-synthetic` writes the stubs. Both keep a writable borrow of `ImageMut<'_>` in a
   structure or closure, which waits for stream 157. That the code reaches the words is
   proved from Bald's own check ([PltReach](../verification/aeneas/PltReach.lean)). Then the hypotheses of `PltCalls.delivers`: the places of the sections (125), the dynamic section and the rows of the symbols (124), and that later writers leave the PLT alone.
5. More examples. [ContentsExample](../verification/aeneas/ContentsExample.lean) has one small file that meets all that `ContentsClaim` says about a file. `GotStoresExample` and
   `GotFilledExample` have thread-local variables, but only a GOT. None has IBT or indirect functions, and nothing shows yet that Bald writes them.
6. The other conditions of 126. `LoaderRows` has `written words` and `resolvers`, once each relocation is in order. For `processor features`, these parts
   are proved: Bald reads the features of an object as the Lean linker does (`PropertyRead`), the merged bits (`PropertyFold`), and that a loader reads these from Bald's note (`PropertyNote`).
   Sorting all words by the class of their property keeps the fold (`PropertyMerge`). What is left in `merge` of `bald-gnu-properties` does not translate: reading in parallel, the order of the
   inputs, their number and the forced bits. Next: that the note stays as written, and that the two headers name it (`LayoutLeads`). `GOT words` follows from the places of the
   sections (`slots_apart` in [GotApart](../verification/GotApart.lean)). `names of the linker`
   follows from the layout ([ImageStageEdges](../verification/ImageStageEdges.lean)), and what other streams have to supply for it is `Edged`. `startup routines` follows from the
   layout, the no-ops that Bald writes and the tags for the loader ([CodeFillRoutines](../verification/aeneas/CodeFillRoutines.lean), `joined`). Next for it: that `write_gaps` in `bald-output-code-fill` finds all
   gaps. It finds those between two files in the middle of a long function with callbacks, so only `FileFill::add` and `serial_gaps` could be proved as they stand. [StartupTable](../verification/StartupTable.lean) has `startup relocations` of a static program,
   if its table of resolvers has the right rows (`Calls`). That Bald writes these is not proved yet. `protection` follows from the layout, too ([ImageStageProtected](../verification/ImageStageProtected.lean)), once the loader's words are in
   the tables that the layout made for them (`Shielded`).
7. **For the exports of 143:** `Correct.limits` in `ClaimStages`. A row of `.dynsym` for a limit such as `_end` that the command does not export needs the right address, too
   ([what the claim asks](link-claim.md#what-a-file-has-to-mean)). By `Case.edges_at`, an address of the layout is right. So it is left to show that Bald writes such rows with the layout's address, or none.
   For static programs without a loader it is proved (`Limits.started`).

## Stream 127: unwinding and startup

Prove `UnwindClaim` of [stream 120](claim-stages.md#unwinding) about Bald: the records in `.eh_frame`, their search table and the records of the PLT, for every
kind of x86-64 output. Then the table of resolvers that a static program runs. Stream 88 has static programs at a fixed address, `write_eh_frame` and links with
65,536 or more records. Its theorems are reused and made more general.

Paused since 2026-12-30. Everything is on `main`, and no branch is needed. Eight older theorems of stream 88 stay on the [list of those without an example](../verification/aeneas/without-example.tsv): `claim`, `bare`, `marked`,
`unindexed`, `joined`, `ordinary`, `sizes` and `shipped`. They speak of the stages of `BaldStage`, so an example needs a whole link with unwind records for which `Placed` holds. `UnwindBald.claim` is meant to replace them, so
nobody has to build that link.

**Proved:** [how the claim finds the records](claim-stages.md#unwinding) that a file has, the search table that Bald writes (`FrameTable`), [the record for the PLT](aeneas.md#small-crates-from-one-catalog) (`PltRecord`), the room for the search table (`FrameRoom`), the slots of indirect
functions (`IpltSlots`), that their stubs jump through them (`IpltJump`), the PLT with its words and relocations (`PltWriter`), and what Bald writes for a record with any number of relocations (`FrameWritten`). Bald collects from an input section
exactly the records that the Lean linker reads, for any headers and relocations (`FrameAny.section_exact`), a small link keeps exactly those whose code it keeps, each with its own header (`FrameMany.serial`), as does `collect_with_policy` for links of any size (`FrameAnyLink.any_link`), both read the same encoding from a header (`CieAgrees`), and Bald reads every header that the Lean linker accepts (`CieAccepts`). [FrameWitness](../verification/aeneas/FrameWitness.lean) and
[FrameWrittenWitness](../verification/aeneas/FrameWrittenWitness.lean) show with a small link that the hypotheses of `any_link` and `written` hold together.

**What Aeneas says** about the functions behind the claim, on 2026-12-24:

| Functions | State |
| --- | --- |
| `walk::records`, `collect_serial`, `retain_live_cies`, `fill`, `in_order`, `relocate`, `EhReloc::store`, `bald_eh_frame_hdr::write` and their helpers | Translated, with theorems of 88 |
| `IpltTable::try_add` | Translated, with a theorem (`IpltSlots`) |
| `x86_64_iplt_jump` and `disp32` | Translated since the first is a function of its own (same output), with theorems (`IpltJump`, `StubReach`) |
| `Plan::hints` and the bytes, place and table row of the PLT record (`describe`, `relocate`, `place`) | Translated, with theorems (`PltRecord`) |
| `IpltTable::address_taken` (only i386 uses it) | Translated, no theorem |
| `attach_eh_frame` | Translated, with theorems: it keeps the records (`FrameAttach`) and makes both sections as the claim about the layout asks (`FrameRooms`, `FrameRoom`) |
| `Tracker` and `classify` in `bald-eh-frame-plan` | Translated since `observe` is split in two (no more instructions in C++ links), no theorem |
| `parse_section`, `collect_with_policy`, `write_run` | Translated, with theorems of 88. Those about `write_run` hold for every kind of output |
| `needed` in `bald-layout-settle` | "Mutable borrows inside shared borrows are not supported yet" |
| `write_eh_frame`, `write_records`, `clear_header_tail` | Translated, with theorems of 88 for links without PLT records (`FrameStored`), and for all links (`FrameBody`) |
| `write` and `write_plan` in `bald-plt-unwind` | Translated, with theorems (`FramePlans`) |
| `attach_one` in `bald-plt-unwind`, which adds the records to the layout | Translated, with theorems (`FrameAdded`, `FrameBooked`) |
| `attach` and `prepare` in `bald-plt-unwind`, which call it | Translated, with theorems for x86-64 (`FramePrepared`) |
| `static_ifunc_words` in `bald-layout-dyn-got`, which counts the rows for address words in a static program | Translated, with a theorem (`StaticIfunc`) |
| `static_ifunc::write` in `bald-output-dyn`, which writes them | "Could not compute a loop fixed point". 157 has a reduced program |
| `bald-reloc-scan-eh` | "Nested borrows are not supported yet" |

A zero word in the middle of an input `.eh_frame` hides the records after it from the unwinder. `ld.lld -r` writes such a file if `crtend.o` is not the last input. No
linker makes that code unwindable. The Lean linker and Bald in GNU mode drop the records, and Bald warns. GNU ld warns, copies the section as it is and writes no search table. LLD 23
[refuses the file](compatibility.md), and so does Bald in LLD mode.

**The claim holds for Bald's writer** in links with at least one record, given what the other stages owe: `claim` in [UnwindBald](../verification/aeneas/UnwindBald.lean), with
[an example](../verification/aeneas/UnwindBaldExample.lean) from the collector to a finished file with `.plt` and `.plt.sec`, and [one](../verification/aeneas/UnwindPlainExample.lean) without `--eh-frame-hdr`. [What it assumes](claim-stages.md#unwinding) stands in `Ready` and `Rest`.

**Next**
1. Prove `Ready` from the other parts of Bald: the walk and the collector (`any_link` and `FrameServed` give most of it), the layout (addresses, short distances, `Beside`), and section GC (`Walk`, that Bald
   keeps what the claim keeps). Prove `Rest` from the writer of the headers.
2. `FrameReused.plt_prepared` gives what `Ready` says about Bald's own records from a call of `prepare`, once the layout has settled. `settle` in `bald-layout-settle` sees to that. Aeneas doesn't translate it yet,
   since it calls a function that changes its arguments (157 has a reduced program).
3. The functions in the table above, first with rewrites that cost nothing.
4. Links without any record, with records for a PLT but no search table, or with a table of 64-bit distances. The proof leaves them out.
5. Static programs at a fixed address (149): prove `StartupTable.Calls` for the rows that Bald writes. `write_iplt` in `bald-output-synthetic` writes one for each stub, and
   `static_ifunc::write` those of address words behind them. By `StaticIfunc.counted`, the layout has room for one row for each such word. Also prove that each `iplt_resolvers` entry is the resolver of an indirect function of the inputs, which links with a loader need, too
   (151 has their rows). Aeneas translates none of the three yet, and 157 has reduced programs: a closure for SPARC that borrows the image, a nested loop that borrows a field of a field, and
   a closure in the middle of `finish` in `bald-layout-assign-finish`, which needs more memory than the machine has.

## Stream 124: dynamic tables

The tables that Bald writes for the loader (dynamic symbols and strings, hash tables, symbol versions, the dynamic section) say what
[the claim](link-claim.md) asks for.

The part about symbols, versions and hash tables is paused since 2026-12-30. Nothing of it is unfinished on a branch. "Next" says what is open, with the plan for a whole link.

- **Stated and tested:** `TablesClaim` in [TablesStage](../verification/TablesStage.lean). [What it says, what it takes from other stages and how it was
  tested](claim-stages.md#dynamic-tables). It is proved that it delivers what [the join](claim-stages.md#the-join) asks of this stream
  ([TablesStageProofs](../verification/TablesStageProofs.lean)), from hypotheses about the other stages.
- **Proved about Bald's Rust** ([details](aeneas.md#small-crates-from-one-catalog)):
  - The GNU hash table of a full link is right, a loader finds every symbol through it, and it asks for the hash of each symbol's name.
  - The numbers of the versions from libraries: each symbol's number leads to the record with the library that provides the symbol, and the version that it gives the symbol (`SymbolVersions`, for all of `build_requirements`).
    The versions that the file defines have records of their own, and exported symbols get their numbers from `.symver` or the script (`OwnVersions`). The control proof of these functions is gone.
  - The two version tables (`.gnu.version_r`, `.gnu.version_d`), and the list of tags in the dynamic section for x86-64.
  - Layout sorts the exports by bucket and moves their names, versions and rows with them.
  - Each symbol gets the row of `.dynsym` that layout gave it, with its own name and version number, however threads share the table (`WrittenSymbols.written`).
  - What the row says, for x86-64: symbols of libraries and of objects, copied variables and their other names, common and undefined symbols and fixed values (`DynamicRows`, `CopiedRows`).
    Symbols of the linker and of scripts have the value from layout and are defined, unless a script leaves them undefined (`LinkerRows`).
    An indirect function has the address of its resolver, or is an ordinary function at its PLT entry (`IndirectRows`, `ScriptResolvers`).
  - The rows, the strings and the path of the loader get to their places in the file, and no other byte changes (`DynamicPayload`).
  - The SysV hash table: a loader finds every symbol through it.
  - The names of the symbols in small links, and the order of the symbols: the hash tables cover every one with an address (`SymbolNames`, `LookupNames`, `SymbolOrder`).
- **Joined with the claim's reader:** the two version tables (`SystemLinkVersionBytes`, and that a loader finds every record: `SystemLinkVersionChains`) and both hash tables (`DynGnuTable`, `DynSysvTable`).
  From the functions that choose the versions to what the reader finds under a symbol's number: `LoadedVersions`.
- **Joined with `TablesClaim`:** its conditions "needed versions" and "defined versions" (`WantedVersions`), and the ten about the entries of the dynamic section (`ReadTags`, `ClaimedTags`), if layout's
  record has the strings, flags and places that the command and the other stages ask for (`Tells`).
  "records of versions" follows from the two version tables, a record for each number, and that only a symbol with a definition has one of the file's own versions ([SystemLinkVersionChains](../verification/SystemLinkVersionChains.lean)).
  For the tables of one link, `RecordedVersions.recorded` gives this condition: each number has a record, and only a symbol that the file defines has one of the file's own versions
  (`Symbols::version`, `WantedVersions.numbers_recorded`). What it needs from the rows is that they give such a symbol a section. The version for packed relocations is there because the command
  had to ask for it. This is a condition on the command's side (`Wanted.limits`), not yet proved about Bald. `recorded` also takes as given the conditions "needed versions", "needed libraries" and
  "places of other tables", that both tables are in the file and have less than 4 GiB, and that no text has a NUL. This found that Bald gave a weak thread-local symbol that nothing defines the version of the program's script. It no longer does.
  "hash tables" follows from what `DynGnuTable` and `DynSysvTable` get from Bald's tables ([SystemLinkHashTables](../verification/SystemLinkHashTables.lean)). So each of the 19 conditions has a
  theorem that gives it from facts about Bald's tables. Not all of these facts are proved for a whole link yet.
  For one row of `.dynsym`, what its bytes, its name and its version number must be for "exports", "copied variables" and "requests" ([SystemLinkSymbolRows](../verification/SystemLinkSymbolRows.lean)).
  Bald's rows are like this for symbols of libraries, copies and their other names, undefined, fixed and common symbols, and symbols that objects define, with the binding that Bald
  gives them, and for symbols of the linker and indirect functions (`RowConditions`).
  If every symbol meets its condition, then the conditions about all of them hold, also "other symbols" and "rows" (`SystemLinkSymbolRows.lists_right`, `others_right`).
  `WrittenSymbols` says which row a symbol has, and `ClaimedSymbols.claimed` gives these conditions for a file with the rows, strings and version numbers of one link, if the row of each symbol
  meets the condition for this symbol.
  [SeatedRows.from_run](../verification/aeneas/SeatedRows.lean) proves the five symbol conditions from one successful `order` and `fill_runs` when
  every nonzero row is a selected global. The numbering comes from layout's map. The writer reads the sorted arrays with `Records.at`,
  the strings come from the original table and each version from its original position. Coverage and the three lists give "other symbols".
  The rules for exports cover fixed values, common symbols (including TLS),
  definitions in sections, indirect functions and linker definitions. All use the same proof about version numbers. There are also rules for
  copied variables, undefined references and imports in shared objects. [SelectedWitness](../verification/aeneas/SelectedWitness.lean)
  proves the premises about selection, layout inputs, strings and a file together for three symbols. It tests the Rust calls by evaluation.
  `SeatedRows.tables_claim` gives `TablesClaim` if the loaded file exhibits this run and the remaining fourteen checks hold there, with
  completeness and preservation of bytes outside the tables still to prove.

**Next**
- The remaining parts of `.dynsym`'s rows: LLD's aliases of indirect functions, and `st_other` for PowerPC (`local_entry`, which is translated).
- The names in the string table: `name_symbols` and `insert_participating` are proved (`SymbolNames`, `LookupNames`), and the texts for the loader are (`LoaderNames`). In links with few symbols, names that
  share bytes stay readable (`CompactNames`). In links with many, `name_in_parallel` gives the same table (`ParallelNames`).
  LLD's order has the same symbols, each once (`RankedOrder`).
- For a whole link: supply the hypotheses of `claimed`, `tags_right`, `records_right` and `tables_right` from one run of Bald's functions, and state `TablesClaim` for them.
  For symbols, derive `Selected` from selection (118, 119), `SymbolNames` and `WantedVersions`, and `Filed` from the payload writes.
  First join the functions that `build_dyn_info` (`bald-layout-dyn-info`) calls one after another: `dynsym::build`, `build_copy_aliases`, `build_requirements`, `order`. A plan:
  1. Each is proved in an entry of its own (`layout-dyn-info`, `layout-dyn-strings`, `layout-dyn-gnu-order`), so the same Rust type is a different Lean type in each. Let them
     [share](aeneas.md) `GlobalId`, `DynStringOffset`, `DynsymMap`, `CopyAlias`, `Global` and `Resolution` (`--share`, `SharedTypes`).
  2. What the first three leave is what `order` may assume (`ExportTable.Given`): rows from `LookupNames.numbered`, one place for each name from `SymbolNames`, `ParallelNames` or `CompactNames`,
     and as many numbers as rows from `SymbolVersions.Versioned.rows`. That no symbol is listed twice (`once`) has to come from `SymbolOrder` and the lists that it gets, and is open.
  3. The names are those of `SpelledSymbols`, if each later step only adds to the string table. The versions are those of `WantedVersions` at the same positions.
  4. With both, `SeatedRows.Run` follows for the writer. Then `RecordedVersions.recorded` applies: that a symbol which the file defines has a section (`placed`) comes from `RowConditions`.
  Extend the join to unlisted symbols and extra copy aliases. Derive values of imported functions at PLT entries and prove the callback agreement for `RecordRows`.
  Then `Tells` for layout's record: see [the ELF part of stream 136](#stream-136-webassembly-sections).
- When 129 and 119 have landed: ask for DT_RELACOUNT in `dynamic symbols` of `Means`, with a damaged file that only this condition refuses.

**For stream 129.** Three differences between the reference and Bald, where GNU ld 2.42 does what Bald does:
- With `-Bsymbolic-functions` or a dynamic list, a shared object calls its own exported indirect function through a JUMP_SLOT with its name. The reference binds it to the file.
- Seeds 2001 and 2547 of `system_link_meaning_random.py`: `--export-dynamic-symbol` for a function that a library also defines, and `-Bsymbolic-functions` with a tentative definition.

One more difference is open: in seed 2197, `-Bsymbolic -Bsymbolic-functions --export-dynamic-symbol=n0` with a tentative `n1` that a library also defines, GNU ld and the
reference leave `n1` open to other files and Bald binds it. Without the library, GNU ld binds it too.

## Stream 125: layout for all kinds

Prove that Bald's own Rust lays out every kind of x86-64 output as [`LayoutClaim`](claim-stages.md#layout) says.

**Done.** The statement, tested on Bald's layouts of all kinds with the usual options. It gives all conditions of the claim that this stream owes, under
[hypotheses about other stages](claim-stages.md#layout), which are tested on the same links. The tests found two faults of Bald, which are fixed.
`ImagePacking` proves every condition about contents, for example the order of constructors and that `__start_x` and `__stop_x` enclose `x`, if the parts lie in their rooms one after the other.

**Proved about the shipped code**, for programs, PIEs and shared libraries:
- [HeaderKinds](../verification/aeneas/HeaderKinds.lean): the exact program headers, in GNU and LLD mode. [LayoutHeaders](../verification/aeneas/LayoutHeaders.lean) gets the conditions about headers from them: no header
  twice, the stack, a header for each table that needs one, and what the kernel reads.
  [ProgramHeaderExample](../verification/aeneas/ProgramHeaderExample.lean) applies both to a small PIE with 13 headers.
- [LayoutContents](../verification/aeneas/LayoutContents.lean) and [LayoutKinds](../verification/aeneas/LayoutKinds.lean), from the theorems of 83 about GNU mode: the inputs lie in their sections one after the other, each
  section has the kind of its inputs, and constructors are in the order that the claim asks for.
- [LayoutEdges](../verification/aeneas/LayoutEdges.lean), from the theorems of 85b: `_etext`, `_edata`, `__bss_start` and `_end` are on the right side of every output section of an ordinary image. For a `.bss` that the file stores it only gives `_end`, as `__bss_start` lies before it.
- [LayoutSeats](../verification/aeneas/LayoutSeats.lean), from the theorems of 123: `.got`, `.rela.plt`, `.plt`, `.plt.sec`, `.got.plt`, `.iplt`, `.igot` and `.rela.iplt` are rooms as the claim asks for these tables, if no
  input has a section of the same name (`Makes.seats`). [DynTables](../verification/aeneas/DynTables.lean): so are `.dynsym`, `.dynstr`, `.hash`, `.gnu.hash`, the three version tables, `.rela.dyn`, `.relr.dyn`, `.interp` and `.dynamic`. Copies lie in rooms of the right kind, behind the inputs and apart from each other (`copies`).
  [OwnSeats](../verification/aeneas/OwnSeats.lean): so are the notes that Bald writes itself, `.note.gnu.property` with the merged properties and `.note.gnu.build-id`,
  and `.eh_frame` with `.eh_frame_hdr`, which `attach_eh_frame` makes ([FrameRooms](../verification/aeneas/FrameRooms.lean)`.rooms`).
- [LayoutOrdinary](../verification/aeneas/LayoutOrdinary.lean)`.claimed`: for an ordinary GNU link, what `bald_layout_default_order::arrange` and `bald_layout_default_addresses::assign` make of its sections, with the headers of
  `bald_output_program_headers`, satisfies all 17 conditions of the claim about places and headers, for programs, PIEs and shared libraries.
  - Assumed of the inputs: `Ready` (for example valid alignments, and one `.got.plt`), `Plain` (behind protected zeros, RELRO protects nothing with bytes in the file. A static program without a GOT can end RELRO with such zeros, in `.data.rel.ro`), `Threaded`, and `Uses` (names like `.ctors` are not for data that
    changes later).
  - Assumed of the drivers, as `Passed`: they hand on what these functions, `tls_layout_in`, `has_tls_sections_in`, `note_groups` and `note_segment` return, the special headers are for the sections that the claim names, those are loaded and the one with the
    processor features is a note aligned to 8 bytes, a program with a loader has PT_PHDR, a PIE or library starts at address zero, and there is room for the headers.
  - The driver's own function gives the same LOADs: [LoadBuild](../verification/aeneas/LoadBuild.lean) proves that `build_load_segments` returns those of `default_segments` for ordinary links.
  - These assumptions can hold together: [LayoutExample](../verification/aeneas/LayoutExample.lean) proves those about the sections, the options and the functions behind them for a small program (`applies`), and runs the
    functions on it, where the others and all conditions of the claim come out true (`#guard`), with lazy binding and with `-z now`.
  - Assumed of Bald: the closure that gives `arrange` the ranks of notes always returns ([NoteRanks](../verification/aeneas/NoteRanks.lean)`.closure_ranked` proves this if every input is in an output section and a merge
    table that exist; `ranked`: each output section gets the number of its first input), and the table of names from GNU ld's script is a constant. The theorems hold for every table of that size
    ([StatementOrder](../verification/aeneas/StatementOrder.lean)`.tie_exact`). Lean takes too long to read this one as Aeneas writes it, with one `let` for each name.
- [OrdinaryStage](../verification/aeneas/OrdinaryStage.lean)`.placed` has the parts about RELRO, the thread-local block and the LOADs, [LayoutUse](../verification/aeneas/LayoutUse.lean) the names that RELRO protects, and
  [LayoutImages](../verification/aeneas/LayoutImages.lean) the headers.
- [BinRooms](../verification/aeneas/BinRooms.lean): the rooms of `LayoutOrdinary` hold the inputs as `LayoutContents` and `LayoutKinds` ask (`finished`, `styled`), if the steps between the binners and `arrange` keep
  the inputs together (`Later`). They can move them all by one distance. That happens in `.bss` when a program copies a library's variable such as `stdout`, since GNU ld and Bald put the copies first.
  `mine` has the inputs of a section in their final order. Until 2026-12-30 the statements took the offsets of the binners for the final ones, so they said nothing about a section whose inputs a step really moves. They also gave
  two objects with an empty `.data` the same piece. Now each stored input comes with its own piece (`LayoutContents.Row`), which has the final offset. `RoomsExample` sorts `.data` into another order.
- [SectionCourse](../verification/SectionCourse.lean) says in plain numbers what such a step is (`Step`), and that steps follow each other (`Step.trans`). A step leaves room for the inputs of a section at one distance.
  It doesn't say that Bald's table has the inputs there: for the steps after the sorts `BinRooms` assumes that (`Stands`), and `place_after`, which moves them, isn't translated. `Course` lists what Bald's driver does from the binners to the order of
  the sections, and `Course.whole` proves that all of it is one step. `Course.free` proves that the names of Bald's own tables are free when Bald makes them. `BinRooms.stepped` and `BinRooms.free` take this back to
  the inputs. Every entry of the catalog can state its functions this way, so the parts join. [The table below](#the-steps-between-the-binners-and-arrange) says which functions are done.
- [LayoutEnds](../verification/aeneas/LayoutEnds.lean): the code of such an image is one run, whichever notes it has, and no data with bytes in the file follows `.bss`. The proofs about `_etext`, `_edata` and `__bss_start` assume this.

Still to be joined: the notes, the unwind tables and an image without large data.

**Next**
- The rest of `Passed`, which [LayoutFinished](../verification/aeneas/LayoutFinished.lean) keeps as `Fits`: that the special headers are for the sections that the claim names (`named`, `live`, `property`). [HeaderSections](../verification/aeneas/HeaderSections.lean)`.all` proves which sections of the finished
  layout `bald_output_header_layout::of` hands to the header writer, for every link without a script. [DynDriver](../verification/aeneas/DynDriver.lean)`.named` proves for x86-64 links that
  `configure_dynamic_sections` hands on the section `.interp`, generated or from inputs, and the loaded section `.dynamic`. It assumes that `append_descriptions` is off (only some linker
  scripts turn it on) and that counts stay far below 2^32. [DynDriverExample](../verification/aeneas/DynDriverExample.lean) proves
  these assumptions for a small PIE with a loader and one function of a library, and runs the function on it, which succeeds. What the later drivers make of them is still open.
  `claimed` proves the rest ([LayoutLeads](../verification/aeneas/LayoutLeads.lean)`.leads`): each of these headers has the place of its section, and a PT_NOTE with the right alignment holds the processor features.
- [The steps between the binners and `arrange`](#the-steps-between-the-binners-and-arrange) that nobody has proved yet, and then one theorem that puts them behind each other. Stream 147 did part of this.
- The drivers. Aeneas translates `ordinary::options` and `ordinary::addresses` of `bald-layout-assign-addresses`, the path of ordinary GNU links, and `has_relro` of `bald-layout-builtin-segments`. It also translates `build_load_segments` of
  `bald-layout-segments` and `empty_starts_with_cursor`, which `headers_apart` calls for `--section-start`, since the pin of 25 December. It rejects `prepare` of `bald-layout-assign-sections` (types without
  `include` first, then an internal error) and `assign_addresses` of `bald-layout-assign` (nested mutable borrows). It does not finish `bald_layout_builtin_segments::layout` in 14 minutes, nor `finish` of
  `bald-layout-assign-finish` in 6.
- Other layouts. LLD mode and chosen addresses take `bald_layout_builtin_segments::layout`, which Aeneas does not finish. With `-z noseparate-code` constants share a LOAD with code, but `BaldStage.Carries` asks for
  exactly the permissions of each section.

### The steps between the binners and `arrange`

For an x86-64 link in GNU mode without a linker script, options that sort sections, `--emit-relocs` or an incremental state, these functions change output sections, in this order. Each but the sorts needs a `SectionCourse.Step`.

| Function | State |
| --- | --- |
| `sort_init_priority`, `gnu_text::sort`, `apply_link_order`, `sort_small_data` in `bald-layout-bin-ordering` | They give the inputs of a section another order. `lay_out` and `lay_out_reordered` pack them (`LaidOut`), and [LaidRows](../verification/aeneas/LaidRows.lean)`.stands` turns that into the `packed` of `BinRooms.stepped`. Open: that each function sorts exactly the inputs of its section, for `sorted`. Aeneas translates all of `gnu_text::sort` with `labels = true`, and `GnuTextSort` and `TextNames` have the parts, but about another entry's copy of the types: give `layout-bin-order` and `layout-bin-ordering` `shared = true` first. It rejects `sort_init_priority`, where a closure that reads the table of placements goes to `add_inputs`. Stream 157 has a small program for that |
| `finish_merge_dedup` | [Stream 84](#stream-84-merged-sections) has `finish_ends`. Not stated as a step |
| Tentative definitions: `common_output`, `allocate_block`, `pack` | [CommonStep](../verification/aeneas/CommonStep.lean)`.block_step` for `append_block`. In GNU mode `allocate_block` does nothing else. [CommonOutput](../verification/aeneas/CommonOutput.lean): `output_step` for `common_output`, which calls `get_default_sec` in GNU mode, and `writable` for the line of `bin_finish` that makes `.bss` writable |
| `set_aside`, which empties the sections where the linker's own bytes come first | [HostedAside](../verification/aeneas/HostedAside.lean)`.set_aside_ok` |
| `properties_note`, `build_id_note` | [OwnSeats](../verification/aeneas/OwnSeats.lean) with [DynSteps](../verification/aeneas/DynSteps.lean)`.makes` |
| `configure_got_section`, `configure_ifunc_sections`, `make_rooms` for copies | `GotSizes` with `DynSteps.makes`, and `CopyPlaces.rooms` with `DynSteps.copy_rooms` |
| `configure_dynamic_sections` | `DynSteps.tables`: the 16 kinds of tables are new sections, and the others stay as they were |
| `attach_eh_frame`, `trim` | `OwnSeats.frames` and `index` with `DynSteps.makes`, for the two sections. No theorem about the rest of these functions as a step |
| `place_after`, which puts the inputs behind the linker's bytes | Assumed (`SectionCourse.After`). Aeneas can't translate it, since `Bin` holds a table of mutable borrows. `SectionCourse.hosted` proves that everything from `set_aside` to here is one step |
| `special_text`, which takes the write permission from `.text` | [SpecialText](../verification/aeneas/SpecialText.lean): `text_exact` finds the first `.text`, and `text_step` proves that nothing changes if it isn't writable. [TextReadOnly](../verification/aeneas/TextReadOnly.lean)`.text_quiet`: in a link that the claim covers it never is |
| `store_relro_zeros` | [OrdinaryOrder](../verification/aeneas/OrdinaryOrder.lean)`.stored` with [StoredZeros](../verification/aeneas/StoredZeros.lean)`.zeros_step` |

In LLD mode `.bss` isn't set aside, so the copies lie behind its inputs. `LayoutRooms.Stored` allows both.

**Paused on 2026-12-30.** Every theorem of this part has an example. To go on:

1. Land the branches `claude/stream-147-source` and `claude/stream-133-source`, so that [links with two empty sections of one name](#stream-10-rust-equivalence) aren't left out.
2. The rows of the table that say "open" or "not stated", `gnu_text::sort` first.
3. One theorem that gets `SectionCourse.Course` from the calls of the driver, with `place_after` as its only assumption, and that Bald's table has the inputs where `Stands` says.

**Done when** `LayoutClaim` is proved for the shipped code, for all kinds of output and the options that the claim covers.

## Stream 131: the claim for WebAssembly

[The claim](wasm-link-claim.md) says what a correct WebAssembly link by Bald is. It covers final links with all options of [the WebAssembly
linker in Lean](link-wasm.md), which meets it on every command (`reference_equivalent`). [Its stages](wasm-link-claim.md#stages) together say exactly what the claim does (`right_iff`),
and proofs of the stages prove the claim (`join`). On real and random links, each module of Bald that the checker sees is right.

**Proved about Bald's Rust:** [the order in which it reads files and loads archive members](wasm-link-claim.md#the-order-of-the-files) is the Lean linker's (`order_right`),
and [the definition that it picks for each name](wasm-link-claim.md#the-definition-of-each-name) is the one that the Lean linker chose (`definitions_right`, `winner_right`).
COMDAT groups go to the first file with them (`groups_right`, `regroups_right`), and objects and definitions follow into wasm-ld's order (`follows`, `firsts_right`).
[Together](../verification/aeneas/WasmChosen.lean) they say that Bald's table of definitions is the Lean linker's (`chosen_right`, `nobody_right`).
[Its records](wasm-link-claim.md#balds-records) are read in one way by all streams (`WasmLinkBald`), and real links fit that reading.

**Paused on 2026-12-30.** The stream's part of [ELF](#elf-first), the visibility of names and version scripts, is described in
[stream 122](#stream-122-selection), with what comes next. For WebAssembly, `main` has what is described here. More is proved on the branch `claude/stream-131-next`, but about a Bald that was
rewritten for the proofs, so it isn't on `main`. Its theorem `given_right` gives `Selected.Fits` for links with archive members, and `objects_fit` does for links that search no
library, both without bitcode, `--wrap`, shared libraries and stub libraries. Next:

1. Wait for stream 157's changes to the fork, which translate the original steps of `archive_resolve`. Then move `WasmStepsNative`, `WasmSetting`, `WasmFollow`, `WasmFits` and `WasmGiven` over to the
   original code. Don't land the Rust of that branch: the steps on `Run`, `bald-wasm-archive-replay`, `bald-wasm-input-queue`, `follow` and `table`, `meet_definition` and the new `made::object`.
2. The names that the linker makes itself (`WasmMadeNames`) and the order of the inputs (`WasmQueue`) need `bald_wasm_gc_roots::prepare` and `bald_wasm_load::load::run`. Today's fork refuses both
   ("Breaks to outer loops", "Could not match the contexts"). Stream 157 has the errors.
3. Then `Job.Selects`. Still assumed: files agree on the kind and type of a name (`typed`, `data`), and the code between the steps hands on what it gets.

Two rewrites from before the rule are on `main`, and could be undone once the fork takes the original: the loop of `archive_resolve` as `rounds` over the trait `Steps`, and the replay
in `load_order.rs` without a constant for traces.

The rows of symbols that the replay reads are right (`rows_right`, `shows_right`), and an object is active exactly if its file is in the link (`active_right`). So are
the numbers of their names (`met_exact`), the names that each archive member offers (`offers_exact`), and the object that each member gets (`admit_exact`). Together
they are what the proof of the order asks for (`good`), and what Bald selects fits the Lean linker's link as far as files go (`selected_right`). The names of
data that Bald defines itself are among those that the claim lets it define (`bounds_right`). The loop that loads members is a function of its own (`rounds`), which keeps all of this
[true](wasm-link-claim.md#the-definition-of-each-name) whichever members its steps choose (`rounds_right`), and then Bald arranges the objects and their definitions as the replayed order
says (`arrange_right`). [One small link](wasm-link-claim.md#the-definition-of-each-name) meets the hypotheses of all these theorems (`linked`, `ordered`).
Lean runs Bald's steps on it to their end (`small_linked`, `small_ready`). Open: what those steps do (`Native`), the ways in which
`archive_resolve` can go around the replay or the table of definitions, that no other definition of the linker's own is added, and the order of the inputs. With that, `Job.Selects`.

**The other stages.** Each needs only its own statement in [WasmLinkStages](../verification/WasmLinkStages.lean). Streams 134 to 140 have the others.

| Stream | Stage | Begin with | Size |
| --- | --- | --- | --- |
| A. Selection | `Job.Selects`, `Chosen` | The caller of the loading order, above | Large. This stream goes on with it |
| B. [Validity](#stream-134-valid-webassembly-modules) | `Sane` | Function bodies are done. `Agrees` for kept functions, then the rest of `Tidy` with stage F | Small |
| C. [Liveness](#stream-137-webassembly-liveness) | `Keeps` | `bald_wasm_gc_walk::walk`, on top of the proved bitmaps | Medium |
| D. [Numbers](#stream-138-webassembly-numbers) | `Numbers` | `bald_wasm_memory_layout::layout`, then the index spaces in `imports::run` and `image_layout` | Large |
| E. [Fields](#stream-135-webassembly-code-and-data) | `Code`, `Data` | Both are proved for whole links, given facts about the files and numbers. Next, those facts | Medium |
| F. [Sections](#stream-136-webassembly-sections) | `Spaces`, `Exports`, `Limited`, `Encoded` | That Bald's imports are those that the claim wants. `Encoded` is proved up to custom sections, and exports are [those of the claim](../verification/aeneas/WasmExportClaim.lean) if Bald's tables mean what they should | Medium |
| G. [Startup and custom sections](#stream-140-webassembly-startup-and-custom-sections) | `Starting`, `Customs` | All code of the linker's own is proved up to its records, and valid. So are the places and fields of custom sections | Medium |
| H. [Reading](#stream-139-reading-webassembly-links) | Arguments, archives and objects | `parse_link` against `Settings.parse`, then the parser of objects against `readObject` | Large |

A and H decide what the records of the others mean, so C and D gain from waiting for the first part of A.

**Done when** each stage has a tested statement that follows from the claim's parts, and the first is proved about Bald. Selection is proved in part.

## Stream 132: the claim in LLD mode

Bald follows LLD unless it is called `ld.bfd` or gets `--flavor ld.bfd`. [The claim](link-claim.md) covers this mode: `EquivalenceFor (.driver "bald")` states it,
and `reference_system_for` proves it for the Lean linker. Other sessions work on the GNU proof that [the inventory](lean-proof-status.md)
describes. Leave their modules (`Driver*` and those that the inventory names) to them, and tell them before changing a definition that they use.

- [Where GNU ld and LLD differ](link-claim.md#where-gnu-ld-and-lld-differ) lists the differences. [The test](../verification/link_mode_differences.py) compares them on real links and looks for links that contradict the claim.
  It found six kinds in LLD mode and more in GNU mode. Now there is none in either mode.
- [SystemLazyExampleClaim](../verification/SystemLazyExampleClaim.lean): the claim speaks about `bald -static -o out lib.a c.o`, which GNU ld's order of search can't link (`asks`, `passed_over`).
  That the Lean linker writes a file for it is only tested.
- [What each stage lacks](claim-stages.md#lld-mode). The first, reading objects, is proved for [all but two rare kinds of objects](claim-stages.md#objects-in-lld-mode): sections, symbols, names, relocations and groups.
  Bald [accepts every object](claim-stages.md#objects-in-lld-mode) that the Lean linker reads and that isn't on a list (`object_accepts_any`).
- [The claim about shared libraries as inputs](claim-stages.md#shared-libraries-in-lld-mode) holds in LLD mode, too, for libraries as linkers write them (`claim_any`).
- An undefined name gets [the same library](claim-stages.md#the-library-of-a-name-in-lld-mode) in both linkers, before `--as-needed` drops any (`same_library_any`).

Paused on 2026-12-30. Everything is on `main`, no branch is left. The last run of [stream 133](#stream-133-proofs-that-keep-passing) has to cover what this stream didn't run:

- After `Resolved.forgo` in `SystemLink.lean`: `--static`, `--dynamic` and the catalog entries that import that file. All 193 modules of `verification/` that depend on it and need no generated module compile,
  and no entry uses a definition or statement that changed.
- The mutants of `dynamic`, `dso-first-definition`, `resolve-bind-undefined` and `elf-finish-resolution` with today's proofs. Those of `input-parse` stopped after 31 rejections, with no survivor.
- An older run at 7f23ea60a0 rejected all mutants of `pe`, `macho`, `args-types` and `args-pe-gnu`, and of these ELF entries: `elf-hash`, `input-name`, `input-parse`, `layout-builtin-step`, `layout-segments`, `output-apply-types`,
  `output-dyn-entry`, `output-dyn-meta`, `output-dyn-tags`, `output-header-layout`, `output-notes`, `output-program-headers` and `output-section-headers`. The other 35 of its 48 ELF entries didn't finish.

**Next:**

1. The library of a name after `--as-needed` in LLD mode (`imported_library`), then names that the linker defines (`MarkedNames`).
2. Let the Lean linker link what it refuses only in LLD mode: two unwind records for one function, and optional limits of removed sections in a shared object.

**Done when** the claim covers the default mode, and the list says what each stage still lacks there.

## Stream 133: proofs that keep passing

On 2026-12-29 nine proof jobs of CI were red, since changes to Bald had not brought their proofs along. They are repaired. That evening the whole
catalog passed, in both overflow modes and with the mutants, and so did every other job of both workflows:
[`aeneas.yml`](https://github.com/kevinheavey/bald/actions/runs/52581631373) on d1ba265237, with the pin 92fc2af12b, and
[`lean-proofs.yml`](https://github.com/kevinheavey/bald/actions/runs/52565835073) on a89eb597b8. The catalog
passed again on [f72b7a000c](https://github.com/kevinheavey/bald/actions/runs/52599099484) and on
[9e7eb99fd9](https://github.com/kevinheavey/bald/actions/runs/52615418724). No nightly run has passed both workflows since.

`scripts/changed-proofs.py` now names each proof that broke that week for the change that broke it. It had missed the WebAssembly suites whose crates only
their Python script names. In its second list a proof can break too, as `elf-relink` did, so run the comparison that it prints.

Three checks now look for what a green run doesn't show. `check-mutants.py`, before a commit, finds mutants that no longer compile. The runner fails for a
theorem that says nothing about some runs, since they reach a function without a model, unless `without-meaning.tsv` lists it. And it fails for a new theorem
without an example. This stream owed 26 examples and proved them. One of them showed that `lookup_reads` had assumed too much of an export trie: that it
reads well from every offset, also in the middle of a node. Now only the nodes that the root leads to count.

On 2026-12-30 all ELF theorems were counted: 3,858 are audited, 3,170 have hypotheses, and 995 had no example in their entry, 51 of these named in the documents of the claim.
The list goes to the streams in the table under "ELF first". That night `lean-proofs.yml` was green. In `aeneas.yml` one job failed, since two modules had the same name.

No job compiled 103 modules that aren't the driver's. All but one of those tried on 2026-12-30 still held, and that one was left over from a proof that is gone.
Most are in a catalog now, in entries that only join the proofs of others. [unchecked.txt](../verification/aeneas/unchecked.txt) lists the rest, among them
the last steps of the incremental links, which need the translations of `check-aeneas.sh --reference` as well as those of the `relink` catalog. It also has 985 modules of
the driver (`Driver*`): many need programs that only scripts of theirs make, such as `check-driver-post-edit.sh`, which no job runs either. [check-proof-modules.py](../scripts/check-proof-modules.py) keeps new modules off it.

The last run of the day, on 52251d0cdf with the work of all streams, found no fault in Bald, but breaks in proofs and tests from changes of that day that crossed. They are repaired, and on 10bb3d77f3 all jobs of
[`lean-proofs.yml`](https://github.com/kevinheavey/bald/actions/runs/52872700739) and all catalogs of [`aeneas.yml`](https://github.com/kevinheavey/bald/actions/runs/52872696915), with their mutants, passed again. The run before: [`aeneas.yml`](https://github.com/kevinheavey/bald/actions/runs/52834335076)
and [`lean-proofs.yml`](https://github.com/kevinheavey/bald/actions/runs/52834338072). `Firm` in [SystemLoads](../verification/SystemLoads.lean) now also covers a library that the loader finds through one that is left out.

An example now has to prove that its functions return, or run them in a `#guard`. A witness for the PLT had only assumed it, for a function that always failed.

**Next:**

1. Start and follow the proof workflows as [stream 107](#stream-107-merging-and-ci) describes, and repair what they report.
   Keep each statement as strong as it was. If Bald is wrong, fix Bald. The slowest shard takes 96 of its 120 minutes, so add shards when catalogs grow.
2. For each repair, ask whether an ordinary edit would break the proof again. Prove what the function returns rather than follow its
   code step by step, as [stream 130](#stream-130-proofs-that-survive-edits) asks. That is done for the repairs of 2026-12-29. `refusal_known` names only the
   options of its statement, and `KeptHint` no longer quotes the code, though a newly called function still needs a fact that it returns. `CacheGc` keeps
   the two revision numbers, since only they reject the mutant that swaps them. `PatchHeader` proves its field reader once, for any position.

Someone else's unfinished proof isn't yours to repair: tell them if you can, and look again later.

3. Give the modules of `unchecked.txt` a job, first those of the incremental links. For the driver's, run its scripts first: `check-driver-post-edit.sh` failed on 2026-12-30, and
   `check-driver-parse-front.py`, `check-quiet-required.sh`, `check-quiet-lto.sh`, `check-version-rules122.py` and about 30 programs in `verification/` (`driver_*.py`, `bind_*.py`, `parse_origin.py`) haven't been tried.
   `driver_command_init.py` and `driver_eager_population.py` pass, and CI runs them.
4. Find a reason or a model for each line without a reason in [without-meaning.tsv](../verification/aeneas/without-meaning.tsv).

**Ongoing** as long as others change `main`: failures there are repaired quickly, every module is in a catalog, and the lists of theorems without an example or without a meaning are empty.

## Stream 134: valid WebAssembly modules

Finished. [Validity](wasm-link-claim.md#validity) of a module now mostly follows in Lean from the other stages of [the WebAssembly claim](wasm-link-claim.md#stages)
and from the validity of the files (`tidy_valid`). As first stated, `Sane` did not follow: no stage says anything of a function that nothing uses. So `Sane` now asks only for what
the others leave open (`Tidy`, and `Agrees` for kept functions). This remains to be proved about Bald:

| Part | With |
| --- | --- |
| Files agree on the types of the globals and tables that a kept function uses, and on the width of memory (`Agrees`). Bald refuses other files | Selection, stream 131 |
| Types, imports, tables, memories, tags, globals, exports, elements and data are well formed. Constant expressions have the right type. Names are UTF-8, and exported ones differ | [Stream 136](#stream-136-webassembly-sections) |
| The start function, the relocator, `__wasm_init_memory` and `__wasm_init_tls` get numbers that name what they should (their code is then valid), and names of custom sections are UTF-8 | [Stream 140](#stream-140-webassembly-startup-and-custom-sections) |

The typing of code that comes from files is settled for every linker.

## Stream 135: WebAssembly code and data

Stages `Code` and `Data` of [the WebAssembly claim](wasm-link-claim.md#stages): each kept function body and segment is in the module, with its fields filled in.

**Proved:**

- `Patcher::value` computes the number that the claim asks for in each field, and `in_place` and `patch_data` fill in a whole body or segment with
  them ([how](wasm-link-claim.md#balds-functions)). They assume `Records.Fits`: what each table of the patcher means.
- `bald_wasm_image_code::emit` appends one code section with these bodies, and each kept function has the claim's body under its number (`code_placed`).
  That is stage `Code`, given the numbers.

- `bald_wasm_image_data::join` gathers all data into output segments, `emit_data` writes them, and movable modules get one segment for all (`emit_movable`).
  When the module starts, each kept segment has its address and the claim's bytes (`data_placed`). That is stage `Data`, given the numbers.
- Both stages hold for a whole link (`code_stage`, `data_stage`), [given facts about the files and the earlier stages](wasm-link-claim.md#balds-functions).
  What a field leads to has a number because of `Keeps` and `Numbers` (`Keeps.found`).
- `Records.Fits` follows from the shared records `Selected` and `Assigned` (`Records.Reads.fits`). `Owed` lists what they don't say yet, mostly table entries,
  GOT globals and imports, which are for [stream 138](#stream-138-webassembly-numbers).
- `bald_wasm_strings::merge` puts every string of a pool where it says, and `Strings::address` finds it there (`merge_ok`, `pools_ok`, `address_ok`).
  [These assume](wasm-link-claim.md#balds-functions) that each segment is in one group.
- Each of these theorems [has an example](wasm-link-claim.md#balds-functions). Most use one small program ([WasmLinkSmall](../verification/WasmLinkSmall.lean)).

**Paused on 2026-12-30** for [ELF](#elf-first). Next, when this goes on ([who owes what](wasm-link-claim.md#balds-functions)):

1. Take apart the assumptions of the two stages with their owners: `Files` and `Fillable` ([stream 139](#stream-139-reading-webassembly-links)), and
   `Listed`, `Found` and `Bounded` ([stream 138](#stream-138-webassembly-numbers)).
2. Bodies whose segment indices change (`rewrite_code`). [The claim leaves out such links](wasm-link-claim.md#which-links) until segments have numbers of their own in it.
3. Every field that the patcher fills has a claim (`Read.claims` in [WasmPatchContents](../verification/aeneas/WasmPatchContents.lean)). `Keeps` doesn't say so.
   [`wasm_link_fields.py`](../verification/wasm_link_fields.py) checks it for each relocation type and kind of symbol. `Link.claimed` proves it from the files, types that
   agree and `Answers`: what is left to ask of each reference. What the patcher refuses gives much of that (`Records.Fits.offset`), and `WasmAsksFound`
   proves Bald's checks of addresses. [Open](wasm-link-claim.md#balds-functions): the steps from those to `Answers`, which need what the closures of
   `imports::run` mean, and that it refuses undefined names. [Stream 136](#stream-136-webassembly-sections) was cutting that function up. Start with `Answers.own`: `loaded_ok` has it, once `reach` is known.

With shared memory, `__wasm_init_memory` copies the segments. That code is part of [stream 140](#stream-140-webassembly-startup-and-custom-sections).
Left out so far: padding for incremental links, data fields that hold a place in the code section, and `--compress-relocations`. For the last, `rewrite_ok` and
`Records.Fits.contents_short` prove that a shortened body has the contents that the claim asks for, and `finished_stage` that `emit` puts finished bodies in
their places. The loop that shortens each function, in a crate where Aeneas can see it, is on `claude/stream-135-compress` and waits for [stream 157](#shared-parts):
Aeneas can't translate a loop over `Object::relocs` yet. Then prove it with these theorems, and land both together.

**Done when** both stages are proved about Bald, given the numbers.

### Stream 135: fields of ELF sections

Paused on 2026-12-30. This is the part of `Contents` about code and data of the inputs, for x86-64 in GNU mode ([the theorems and their files](claim-stages.md#contents)).

**Proved:** `program_decided` in [WholeStops](../verification/aeneas/WholeStops.lean). For a section of a program or a shared library, the loop over its relocations either stops with an error, or `Case.holds` accepts
the section. That covers plain fields, merged constants, calls, uses of the GOT, words for the loader and accesses to thread-local variables, changed or not. `new_whole` in
[ApplyImage](../verification/aeneas/ApplyImage.lean) has the state that `Section::new` builds from the layout's tables.

**What it takes as given** (`Held` in [WholeSection](../verification/aeneas/WholeSection.lean) and the structure of each kind of record):

- The addresses in Bald's table are those of the layout (`here`, `block`, `thread`), from 125. For merged constants they are those of the right pieces (`fragments`), from 84.
- Each word of the GOT, each descriptor and each entry of the PLT does what it is for (`words`, `threads`, `filled`, `entry`, `sent`), from 123 and 146. [GotFilled](../verification/aeneas/GotFilled.lean)
  proves this for the words that Bald writes.
- The loader changes only words that a relocation of the section names (`writes`, `entries`), and gives them their addresses (`pointers`), from 151.
- The file has the bytes that the loop leaves (`bytes`): no later writer changes them.
- Fields of 8 and 16 bits have values that fit ([one kind of them is right and still refused](claim-stages.md#contents)), and `-z call-nop` isn't given (`Fine`).

**Next**, in this order:

1. Take the assumptions about the GOT from Bald's table. `claude/stream-135-got` has it in `WholeSlots`: if each entry of the table does what it is for (`Served`), then `words`, `threads` and `filled` hold.
   These theorems are proved. Open is one lemma of its example (`no_globals` in `SharedExample`), and the module isn't in the catalog yet. Then prove `Served` from `GotFilled`.
2. Sections that Bald relocates in parts. `parts::split` divides code sections of at least 64 MiB with 2^18 relocations or more, and sections that aren't loaded with 2^17 or more. The theorems are about one part
   from offset 0 (`S.base = 0`). They need any offset, and that the parts share no byte (`code_part` checks it). `parts::apply` collects writable slices in a vector, and nobody has tried to translate that.
3. References to discarded sections (`absent` in `row.rs`), sections that lose bytes or have a flipped branch, and `apply` itself, which reads the relocations and makes the caches around the loop.
4. LLD mode: [what it changes](claim-stages.md#contents). `Whole.gnu` is where the theorems assume GNU mode.

25 theorems of this stream have no example and are marked `later` in [without-example.tsv](../verification/aeneas/without-example.tsv). They belong to
[the older claim for freestanding links](link-reference.md), and the join of today's claim (`driver_system`) uses none of them. A few are steps in other proofs: `address_constant` in `GlobalStage` and `LocalStage`,
`Bound.offers` in `BindNames`, and `linked` and `sorted` of `LinkedOrder` in `AddressedStage`. An example needs a whole freestanding link. Decide whether they are still needed once the new theorems cover the same ground.

## Stream 136: WebAssembly sections

Stages `Spaces`, `Exports`, `Limited` and `Encoded` of [the WebAssembly claim](wasm-link-claim.md#stages). The writers of the sections are proved for the
rows that they get. That these are the right rows is only proved for exports.

For `Encoded`, [WasmLinkFrames](../verification/WasmLinkFrames.lean) says when a file made of sections decodes to a module and where its bodies are
(`decode_file`, `located_file`), and Bald's room for edits [is proved](../verification/aeneas/RoomReserve.lean) to change neither.
Stream 135 proves what the code and data sections hold, and this stream all others, their order and the data count.

**Examples.** All theorems of this stream have one. [WasmModuleRun](../verification/aeneas/WasmModuleRun.lean) runs `emit` on a module of one file, with a
function, a variable, a global and a table. [WasmModuleExample](../verification/aeneas/WasmModuleExample.lean) proves that its exports are those that the claim
asks for, and that the bytes decode to the module. New theorems about these sections can use it.

**Next:**

1. `Exports` is [proved](../verification/aeneas/WasmExportClaim.lean), and the rows go into the section, if `Stands` and `Asks` hold for Bald's tables. Selection and
   layout owe those.
2. `Spaces`: an import, a table or a tag has the number of [its place in Bald's lists](../verification/aeneas/WasmImportSpaces.lean), and
   [each table entry](../verification/aeneas/WasmTableEntries.lean) the function of its place. [A global of an input](../verification/aeneas/WasmGlobalSpace.lean)
   is that of its file, if the reader of objects is right. `Based` holds for elements. Next: that Bald imports only what the claim wants (`Wanted`), and that layout
   gives these numbers (with stream 138).
   For `Limited`, [the memory's limits](../verification/aeneas/LimitClaim.lean) are those of the claim, and segments fit in a table that is large enough. [The table of functions](../verification/aeneas/WasmTableExtent.lean)
   is large enough, also if a loader makes room for it (`table_room`). [Data](../verification/aeneas/WasmDataLands.lean) and
   [the stack](../verification/aeneas/WasmStackRoom.lean) end where the heap may begin, and [`dylink.0` asks for enough alignment](../verification/aeneas/WasmLoaderAlign.lean). [A loader also learns](../verification/aeneas/WasmPrefixTold.lean)
   the size of memory, the libraries and the paths. Left is what `dylink.0` says about weak imports and
   thread-local exports (`Described`), and to join all of this to `Sized.all`.
3. `Encoded` is [proved](../verification/aeneas/WasmFileWhole.lean) (`file_encoded`), given what the code and data sections read as (stream 135). Left are
   custom sections after them: that Bald appends each as a section (stream 140).
4. What validity (`Tidy`) asks of these sections, by agreement with stream 134. Proved: [exports are in range](../verification/WasmLinkTidyExports.lean)
   if those of the linker's own are, for every linker, and Bald's [own globals and segments](../verification/aeneas/WasmSectionTidy.lean) are well typed.
   So are [a memory](../verification/aeneas/LimitClaim.lean) (`limits_valid`) and the table of functions (`type_valid`). Left: types, imports, tables of the inputs and tags, globals and segments of the inputs, and that names are UTF-8 and those of exports distinct (see below).

**On hold since the focus is on ELF.** This is what to go on with, in this order:

- `Spaces`, imports: branch `claude/stream-136-prefix` proves which symbol each import stands for (`WasmImportAll`, with an example and 11 mutants). There, `imports::run` is cut into
  functions of a new crate, `bald-wasm-import-rows`, since Aeneas can't translate the whole. Stream 157 fixes that. Then prove it about the original function, or land the cut without two of its
  changes, which the present Aeneas doesn't need: `FunctionImports` without the list of symbols, and a copy of `bases`.
- `Described`, weak imports: Aeneas can't translate `dylink::weak_imports` yet, because its loop conditionally puts pairs of borrowed strings into a map. Stream 157 has a small
  program for that. [IterEnds](../verification/aeneas/IterEnds.lean) has the steps for its chains of iterators.
- `Described`, thread-local exports: Aeneas stops at the `if` in `dylink::tls_exports` with `-strict-joins`, which the runner uses (an internal error in `InterpReduceCollapse.ml`). It is with
  stream 157. Branch `claude/stream-136-tls` has the model of the sort and the lemmas for it (`SortedPerm`). What is left is to show that the rows are the thread-local exports with their flags,
  in some order.
- `Tidy`, distinct export names: `choose_exports` takes the names of symbols from a sorted map, and refuses an export of its own if a symbol or the memory has the name. Only the exports for
  the runtime of threads (`Runtime::export`) are added without a check. They are safe because `bald_wasm_gc_roots::prepare` refuses programs that define these names, which it didn't until the search
  for this proof found it. So the proof needs as its premise that no exported symbol has the name of a runtime export. It also needs models of `contains` of `BTreeSet` and of hashbrown's map, and
  `export_exact` and `runtime_exact` have to say which names they add, not only that each has a reason.
- `Limited`: join what is proved to `Below` in [WasmLinkLimited](../verification/WasmLinkLimited.lean).

**Done when** the four stages are proved about Bald, given the numbers and the kept names.

### Its ELF part: the dynamic section, headers and `File.open`

Paused on 2026-12-30 with nothing unfinished. Stream 143 has the symbols, versions and hash tables.

**Proved about Bald**, for x86-64 without a linker script and, for the dynamic section, in GNU mode:

- The dynamic section has exactly the tags that layout's record asks for (`DynamicTags.listed`), and the claim's reader finds this list in the file (`ReadTags.read_tags`).
- The ten conditions of `TablesClaim` about these tags follow from `Tells`, which says that layout's record is what the command asks for (`ClaimedTags.tags_right`, `strings_right`).
- The six conditions of `Tells` about flags follow from the options of the whole link ([RecordFlags](../verification/aeneas/RecordFlags.lean)`.commanded`). `configure_dynamic_sections` also keeps the
  offsets of all names, and counts for DT_RELACOUNT all relative relocations or those that can't be packed ([LayoutRecord](../verification/aeneas/LayoutRecord.lean)`.recorded`).
- The ELF header and the program headers of every kind of output, and that the claim's reader finds them ([UsualFile](../verification/aeneas/UsualFile.lean)`.written`, `read_back`).

**Proved about the claim:** when `File.open` succeeds ([SystemLinkOpened](../verification/SystemLinkOpened.lean)`.accepted` with a dynamic section, `Parts.opened` for any file), and that each room of a right
layout is in the file as a whole ([ImageStageMapped](../verification/ImageStageMapped.lean)`.room_fits`).

**Assumed, and what comes next:**

1. `RecordFlags.commanded` assumes `Commands`: that `bald_elf_link_options::build` hands the command's options on. Aeneas ran on this function for over 7 minutes without an end, with the shared code after conditions
   (`--labels`). Without it, Charon needs more than 10 GB. Find out what makes it slow, and give stream 157 a small program for it.
2. It also assumes that a link with a table for indirect functions in DT_JMPREL has a PLT (`lazy`). `IfuncRouting::new` makes sure of that unless Android's packed relocations are on, and `configure_plt_relocations`
   then returns the sections.
3. The names: `needed`, `soname`, `paths`, `texts` and `only_` of `Tells`. They come from `append_loader_strings`, which Aeneas can't translate. Stream 157 has a small program for each of three reasons: a map over borrows
   from items with a lifetime, a closure in a `flat_map` closure, and constraints on associated types. `LoaderNames.append_exact` proves the single step.
4. `settings` and `relative_` of `Tells` speak of what other stages place (123, 125 and 126).
5. For `accepted`: that no two relocations change the same byte (126) and that the packed ones can be read (151). The version tables are readable by `WantedVersions`.
6. For `TablesClaim.apart` and `complete`: that the writer of the dynamic section changes nothing else and succeeds. Nothing is proved about that.
7. LLD mode (stream 132): `DynamicTags.Plain` asks for GNU mode.

## Stream 137: WebAssembly liveness

Stage `Keeps` of [the WebAssembly claim](wasm-link-claim.md#stages): everything that kept things need is kept.

**Proved:** closed marks give the stage (`Closed.keeps`), also in terms of Bald's rows (`Reached.closed`), and [the ordered walk](wasm-link-claim.md#what-stays) closes its marks (`walk_exact`, `reached_exact`),
if Bald's objects have the relocations of their files (`Reads`). [Reading objects gives that](../verification/aeneas/WasmReachSaid.lean) (`reads_said`), and `Numbered` and `Mirrors` too (`numbered_said`, `mirrors_said`). The walk starts with the exports that flags and options ask for, and
with what each file keeps (`begin_exact`, `flagged_exact`). A file with anything live has its constructors run (`runs_exact`). The names in
`--entry` and `--export` lead to marked definitions (`asked_exact`), and names that nothing defines are refused (`names_granted`). [The parallel walk](wasm-link-claim.md#what-stays) of large links
marks what the ordered one would (`jobs_exact`).

**Next:** the premises that selection owes: `Owns`, those of `asked_exact`, and that a definition which its file keeps is active and not dropped (131). Then join them.

**Done when** the stage is proved about Bald, given the chosen files and definitions.

## Stream 138: WebAssembly numbers

Stage `Numbers` of [the WebAssembly claim](wasm-link-claim.md#stages): indices, table entries and addresses are in range, aligned and apart.

[Data placement is proved](wasm-link-claim.md#where-bald-places-data) for fresh links: each live segment is aligned, in order and apart from the others, also with merged strings.
So is the order: every live segment stays in the list, and thread-local data is not mixed with other data.

[The numbers of functions are proved](wasm-link-claim.md#which-numbers-functions-have) too: each is a place in one list of all functions.
So are [the numbers of imports](wasm-link-claim.md#which-numbers-imports-have), [table entries, and the module's own globals and
tags](wasm-link-claim.md#table-entries-and-the-modules-own-globals-and-tags).

[The stage follows](wasm-link-claim.md#from-these-numbers-to-the-stage) from facts about the plain record `Assigned` (`Given`). A table there says which function of Bald
gives each fact, and which are left.

**Paused** since 2026-12-30. Nothing is half done, and all theorems are on `main`. Of the branches `claude/stream-138*`, three hold something that `main` lacks:
`-reduced` and `-taken` (below), and `-strings`, with a proof that every name reads back from a table of strings. That one is about a rewritten `bald-string-tail`, so it has to be
moved to the original code. `-scan` is for [merged sections of ELF links](#elf-first).

**Waits for stream 157.** Once the fork is fixed, these functions translate, and what they owe can be proved. The programs are in `crates/bald-wasm-memory-values/src/reduced.rs` on
`claude/stream-138-reduced`, which is not for `main`. Aeneas rejects a closure that captures something which holds a borrow in a closure or an iterator of its own (`own` is the smallest).

- `bald_wasm_memory_values::assign`, for its closure `other` with a `LazyCell`: the numbers of symbols that no object defines, and those of `__wasm_init_tls` and the constructors.
- `bald_wasm_image_layout::layout::prepare`, for its walk over code and data: table entries, the wrappers of commands and `Covers` for slots. The rest of it translates with
  `--labels --include 'bald_wasm_object::numbering::_'`. `claude/stream-138-taken` moves the walk into another crate. That is only for `main` if stream 157 says that the fork can't learn it.
- `bald_wasm_imports::imports::run`: imports, `Bounded`, and `Covers` for imports and the linker's own names. Aeneas is too slow on it.

**Next:**

1. Read `Assigned` from what Bald's functions return, and fill in the facts of that table one by one. `Assigned.Lists` in [WasmLinkCounted](../verification/WasmLinkCounted.lean)
   says what lists of kept items have to be, and `Covers` in [WasmLinkAsked](../verification/WasmLinkAsked.lean) what else has to have a number. Most of `Covers` waits as listed above.
2. Then [how numbers get to symbols](wasm-link-claim.md#the-numbers-of-symbols) that no object defines (`assign`).
3. What the other stages ask of the numbers. `Found` and `Roomy` [follow](wasm-link-claim.md#balds-functions) from smaller facts now: `Holding` in
   [WasmDataFound](../verification/aeneas/WasmDataFound.lean), and three about the written module in `roomy`. Of these, `dylink::alignment` can be proved today.
   `Bounded` in [WasmLinkFilled](../verification/WasmLinkFilled.lean) waits. Segments with one address come in order, the empty one first. Then `Owed` in
   [WasmLinkFieldsBald](../verification/WasmLinkFieldsBald.lean): what the patcher's tables mean, which `Assigned.Fits` could say.
4. `segments_ok` assumes that the list has existing segments, each with an alignment below 2^64. The reader and the marks of live segments give that.

**Done when** the stage is proved about Bald, given the kept things.

## Stream 139: reading WebAssembly links

`join` in [WasmLinkStages](../verification/WasmLinkStages.lean) takes for granted that Bald's records say what is in the command line and the files. This proves it.

**Proved** ([how](link-wasm.md#what-is-proved-about-balds-parser)), if the rest of the file was read alike:

- The symbol table (`symbols_held`). `Holds` says what Bald's `Symbol` means.
- The relocations of each function body, segment and custom section, from all relocation sections of the file (`object_relocations`). `Is` says what Bald's `Reloc` means.
- What is in each section: imports, function types, tables, memory, tags, globals, bodies, segments with their names, constructors and COMDAT groups. Each has a function of its
  own in [bald-wasm-object-sections](../crates/bald-wasm-object-sections/src/lib.rs), and so has the loop over the sections. `sections_read` has all but
  the linking section together, and `linking_held` has that one.
- The exports of functions (`exports_read`).
- The function types (`types_read`), which merging the types of all files (`intern_input_merges`) begins with.

Also proved, for objects of Bald that say what their files say ([`Says`](../verification/WasmLinkSays.lean), without the types of a translation):

- What selection (`Stands`, `Owned`, `Read`), the walk for live symbols (`Reads`, `Numbered`, `Mirrors`) and the patcher (`Files`) need to know of objects.
  The last two also hold after selection has marked chunks as grouped or discarded.

Beyond that:

- The Lean linker takes segments for thread-local by the names `.tdata` and `.tbss` too, as wasm-ld and Bald do.
- [Which files only one of the linkers accepts](link-wasm.md#what-is-proved-about-balds-parser), and what wasm-ld does with them.

**Waiting for the Aeneas fork** ([stream 157](#shared-parts)), both proved for Bald's functions cut into smaller ones, which are not to land:

- *The whole object.* `object_held` joins the theorems above for `parse_inner`, and `object_says` gives `Says` from it. Branch `claude/stream-139-wip`, in WasmParseWhole and
  WasmParseSays, with an object from clang (WasmParseSmall). With `labels = true` in the entry, Aeneas still fails in three places of `parse_inner`. When it doesn't, take `parse_inner` as it is on `main`,
  add `labels = true` to `wasm-parse`, and move the proof over. `object_says` doesn't mention the smaller functions. `Says` has had `exports` since, which `exports_read` gives.
- *The scan of an archive member.* It has to offer the names that `readObject` defines, in the order of the symbol table, for `scanned` of [selection](#stream-131-the-claim-for-webassembly). Branch `claude/stream-139-next`, in WasmScanReader, WasmScanSymbol
  (`symbol_meets`) and WasmScanTable (unfinished). Aeneas fails in one place of `Lazy::read` in [bald-wasm-archive](../crates/bald-wasm-archive/src/archive.rs). Small programs that show the faults are in `reduced/` there.

**After that,** in this order:

1. `discarded::filter`, which skips relocations of debug information that `-strip-debug` drops. The Lean linker drops the sections later.
2. `load::run`: which files are read and which members are loaded, from these facts and those of [selection](#stream-131-the-claim-for-webassembly).
3. `bald_wasm_args::parse_link` gives what `Settings.parse` gives, or refuses.

**Done when** Bald's records of each input agree with the Lean linker's, for every file that both accept.

### Reading ELF objects

The [ELF part](#elf-first) of this stream (79). [What is proved and what is assumed](claim-stages.md#objects-as-inputs):

- `parsed_means` in [ReaderWhole](../verification/aeneas/ReaderWhole.lean): Bald parses each object that the command selects, and its record is the object that `Means` reads. This is for GNU mode without a relink cache, and for objects without
  GCC's intermediate code.
- `object_means` in [ObjectMeans](../verification/aeneas/ObjectMeans.lean): the step from the older words (`Reads`, `Indexed`) to those of the claim. Stages that still use the older words can take it from here.

**Next:** GNU properties (`features` and `markers` of the claim's object), the origin that callers add, LLD mode (`object_accepts_any` is there), then the assumptions that are left: `CacheHolds`, `Brought` and the decoders.

Paused on 2026-12-30. These theorems of `input-parse` have no example yet: `cache_holds`, `object_gives`, `loaded_kept`, `sharded`, `object_file_reads`, `object_file_relocations`, `checked_rows` and `member_supplies`.

## Stream 140: WebAssembly startup and custom sections

Stages `Starting` and `Customs` of [the WebAssembly claim](wasm-link-claim.md#stages).

**Proved about Bald's Rust,** in [bald-wasm-linker-code](../crates/bald-wasm-linker-code/src/lib.rs):

- `constructors` gives the constructors that `Link.running` asks for, each once and in order (`constructors_running`). It assumes that the caller passes the files in the
  order of the link, and that its closure finds a function for exactly the symbols that `Link.lists` and `Link.runs` count. For the closure of `walk`, `runs_counted` in
  [WasmReachRuns](../verification/aeneas/WasmReachRuns.lean) proves that from the marks of the walk.
- The bytes of `call_constructors` are what `Link.Made` asks of `__wasm_call_ctors` (`call_constructors_made`), if each call has the number and results of
  the constructor in its place.
- The bytes of `command` are what `Link.IsCommand` asks of a wrapped command (`command_made`), if it gets the numbers of the functions that it calls. `wrappers` makes one for each
  command, at the number that exports use (`wrapped_ok`).

In [bald-wasm-runtime](../crates/bald-wasm-runtime/src/runtime.rs), if the segments, addresses and globals that Bald passes are those of the link:

- `init_memory` writes code that fills shared memory once. `boot?` finds that in it, and `Block.Ready.begins` proves the claim's `Begins.boot`.
- `init_tls` writes a `__wasm_init_tls` that gives each new thread its thread-locals (`init_tls_made`). They are those of the first thread (`Block.Ready.setsUp`).
- `start` calls its parts in turn (`start_reads`). They may set globals before memory is filled (`Opens`).
- `apply_relocations` and `init_bss` set globals, store addresses and clear memory, and nothing else (`apply_relocations_reads`, `init_bss_reads`). `Home.Loaded.loads` and
  `Block.Ready.loads` prove all of `Loads` from that, without and with shared memory.
- All these functions are valid WebAssembly (`init_memory_valid` and four more), if the numbers in them name globals and segments of the right types.

Custom sections other than debug information, whose places the claim has in `Link.joins`:

- `places` and `gather` in [bald-wasm-customs](../crates/bald-wasm-customs/src/parts.rs) make one section for each name, with the part of each file where the claim looks for it
  (`customs_exact`). They get the inputs' sections as rows, in the order of the link.
- `CustomSections::patch` in [bald-wasm-patch](../crates/bald-wasm-patch/src/lib.rs) fills in the fields of a part as the claim asks, given the numbers (`patch_ok`).

`__start_x`, `__stop_x`, `__rodata_start` and `__rodata_end` are [where the claim wants them](wasm-link-claim.md#the-stack-the-heap-and-the-names-of-these-places), given the
addresses of the segments, except in a section that mixes strings with other data.

The linker's own globals hold [what the claim asks of their names](../verification/aeneas/WasmGlobalMade.lean). `__tls_base` does so also if the start function sets it
(`Block.Ready.first`, `Home.Loaded.holds`). `__heap_end` and `__wasm_first_page_end` are the size of memory and of a page (`sizes_named`).

The linker's own functions are in the code section at the numbers that they have (`parts_placed`), and code finds each data segment by its number (`Numbered.data`).

[The addresses that start-up code stores](wasm-link-claim.md#addresses-that-start-up-code-stores) are those that the claim asks for, no more and no fewer (`listed_ok`, `others_ok`, `stores_hold`).
So are [those in globals](wasm-link-claim.md#globals-that-hold-the-addresses-of-symbols) (`lists_ok`, `Pointers.hold`), given the map from symbols to these globals from stream 138.

**[All this together is the stage `Starting`](wasm-link-claim.md#from-startup-code-to-the-stage)**, if Bald passes the right numbers (`starting_alone`, `starting_shared`). The table
there says which.

All conditions of the theorems about memory and threads held for 130 links of the tests, 69 of them with threads. Those on the relocator, on start functions without
threads and on types held for 114 links, half of them with threads. They are programs and shared libraries, and the numbers come from a dump of Bald's or from the module.

The theorems about Bald have examples that meet their assumptions. Most use one of two small links with threads:
[a program with fixed addresses](../verification/WasmLinkStartedExample.lean) and [a movable library](../verification/WasmLinkLibraryExample.lean), which stores the address of a
variable in its data and in a thread-local.

**What is left,** since the stream stopped here for [ELF links](#elf-first) on 2026-12-30:

1. The branch [`claude/stream-140`](https://github.com/kevinheavey/bald/tree/claude/stream-140) waits for stream 157. It proves that the inputs' custom sections in the output are
   those that the claim lists, each where the claim looks for it (`rows_ok`, `joins_ok`), with an example and mutants. Its Rust was rewritten for that. The original loops are
   in `layout::prepare` and `image::image`. Aeneas refuses them, since they collect the names of sections that also hold borrowed bytes. When the fork takes
   them, move them into functions unchanged, and the proofs over to these. `customs_exact` on `main` says the same of the joining alone.
2. After `global_addresses`, `image::image` sorts the list and drops repeats itself. Aeneas gives the closure of `dedup_by_key` a wrong type. `settles` proves that step for lists.
   When stream 157 has fixed the type, move the two lines into `global_addresses`.
3. That `image::image` and `layout::prepare` pass on what these theorems are about. Both are too long to translate. What is left between the functions that decide something are the
   arguments, and the numbers of stream 138.
4. `runs_counted` asks `Sources` of the reader of objects, and the rows of custom sections ask `Reads`. Stream 139 has these.

**Done when** both stages are proved about Bald, given the numbers.

## Stream 141: the claim for Mach-O

[The claim](macho-link-claim.md) says what a correct Mach-O link is, for programs, dylibs and bundles on arm64 and x86-64, from the command line to the finished file.
It is proved for [the Mach-O linker in Lean](macho-linker.md) on every command (`reference_equivalent`). [Its stages](macho-link-claim.md#stages) together say exactly what
the claim does (`right_iff`), and proofs of the stages prove the claim (`join`). On real and random links, each image of Bald that the checker sees is right.

**Proved about Bald's Rust:** [optimization hints](macho-link-claim.md#optimization-hints) are carried out as the claim allows (`object_hints`). That is the first stage proved, not
the first of a link: it needs no other stage.

[Its records](macho-link-claim.md#balds-records) are read in one way by all streams (`MachoLinkBald`), and real links fit that reading.

Work on this stream stopped on 2026-12-30 for [ELF](#elf-first).

**Stage A, selection,** is proved from the files to the names: `selected_fits` gives [`Selected.Fits`](macho-link-claim.md#from-loading-to-the-later-steps) for a whole link. It joins these parts:

- [Which archive members are loaded, and in what order](macho-link-claim.md#loading-archive-members): each call of `extract` or `ordered::extract` (`round_is`, `round_line`), any number of rounds (`loop_is`), and
  that the Lean linker's run is one of these for every command (`jobOf_ends`, `chose_reads`).
- What the driver passes to them: [names](macho-link-claim.md#loading-archive-members) (`driver_is`, `driver_line`), their numbers, the names of each file (`names_searched`), which names libraries hide (`hides_is`), and the lists made
  from them (`passes_hold`, `line_holds`).
- [What each name means](macho-link-claim.md#which-definition-a-name-has), from the rows of the objects to the tables before and after the aliases (`listed_is`, `tables_hold`, `right_is`, `names_fit`).

**Next:**

1. That the arguments give the walk the same files, names and libraries, with stream 150. That is where `Plain` and the first run of `loop_is` come from.
2. That Bald's tables hold what `Begins` says. Each entry is proved (`choice_is`, `all_is`, `library_is`); left is that the threads and maps in `resolve` of `bald-macho-symbol-plan` keep them.
3. [The order in which libraries are searched](macho-link-claim.md#which-library-a-name-comes-from): its levels are proved (`order_is`). Left are the rounds around them in `order` of `bald-macho-library-search`. Aeneas stops there with
   an internal error, which stream 157 has.
4. `load_overrides`, which loads members for tentative names (`Choosing.improve`). `extract_is` covers its part of `extract`, and links where it finds none are covered (`run_idle`). Aeneas can't translate its choice of members as it is.
5. An archive's own `_objc_msgSend`: the Lean linker loads it after everything else, and Apple's linker and Bald [at the first call](macho-link-claim.md#loading-archive-members). Only the order of files differs. The Lean linker should
   follow Apple's.

Read, not proved: that the driver's loop does the rounds of `Loop`. Aliases in objects (`N_INDR`) and labels that Bald ignores stay assumptions, since no compiler makes them.

**The other stages.** Each needs only its own statement in [MachoLinkStages](../verification/MachoLinkStages.lean). They meet in the records of [MachoLinkBald](../verification/MachoLinkBald.lean): `Selected` for
what is read and chosen, `Assigned` for addresses. D to H are streams 150 to 154, B is stream 155 and C is stream 156.

| Stream | Stage | Takes as given | Size |
| --- | --- | --- | --- |
| A. Selection | `Selects`, `Chosen` | H: what a file says. It gives `Selected.Fits` | Large. This stream goes on with it |
| B. [Liveness](#stream-155-mach-o-liveness) | `Keeps` | `Selected.Fits` | Medium |
| C. [Addresses](#stream-156-mach-o-addresses) | `Laid`, `Places` | `Selected.Fits`, the kept pieces. It gives `Assigned.Fits` | Large |
| D. [Fields](#stream-151-mach-o-fields) | `Cells`, `Fields`, `Bytes` | `Selected.Fits`, `Assigned.Fits`, `Assigned.Written` | Large |
| E. [Pointers and startup](#stream-152-mach-o-pointers-exports-and-startup) | `Pointers`, `Exports`, `Starting` | `Selected.Fits`, `Assigned.Fits`. It gives the cells of `Assigned.Written` | Medium |
| F. [Unwinding](#stream-153-mach-o-unwinding) | `Unwinding` | `Selected.Fits`, `Assigned.Fits`, and the cells of personality functions | Medium |
| G. [Header and libraries](#stream-154-mach-o-header-and-libraries) | `Asked`, `Libraries`, `Readable` | `Selected.Fits`, the addresses of sections. It gives the libraries of `Assigned.Written` | Medium |
| H. [Reading](#stream-150-reading-mach-o-links) | Arguments, archives, objects and stubs | Nothing. It gives `Selected.Fits.rows` | Large, independent of the others |

**Done when** the claim and its stages are tested and the first stage is proved about Bald. Both hold, and A is left.

## Stream 142: the claim for PE/COFF

[The claim](pe-link-claim.md) says what a correct link of a `.exe` or `.dll` by Bald is, for `lld-link`, `link`, `ld.lld` and `ld`. The Lean linker meets it on
every command (`reference_equivalent`). [Its stages](pe-link-claim.md#stages) together say exactly what the claim does (`right_iff`), and proofs of the stages prove the claim
(`Pipeline.join`). On real and random links each file of Bald that the checker sees is right. The first stage, [headers](pe-link-claim.md#the-headers-stage), is proved of Bald's Rust.

[Its records](pe-link-claim.md#balds-records) are read in one way by all streams (`PeLinkBald`), and real links fit that reading.

**Paused since 2026-12-30.** What is left here is stage A, base relocations and corrections, and most of it waits for the Aeneas fork ([stream 157](#shared-parts)). A fix for the most common
reason, `get_mut(..).context(..)?`, is finished but not in the fork yet: `held/fork/borrowed-params.patch` on `claude/stream-142-writers`. `held/README.md` there says what it does, how it was
tested and how to apply it.

**Start here:** take that patch into `lean-fixes`, move the pin, and prove `write_imports` from its draft. The other rows below each need one more fix.

**Proved of stage A**, all described in [Base relocations](pe-link-claim.md#base-relocations) and [Corrections](pe-link-claim.md#corrections):

- `Rebased` holds if Bald's list of places is right (`rebased`), and a loader finds that list. The list is right if Bald goes through the sections that count, each adds what its fields need, and
  the rest is elsewhere (`swept_collected`, `aside_elsewhere`). `Sweeps`, `Covered`, `Lone` and `Collected` held in all real and random links that were compared.
- One section adds what its fields need, if each relocation is `Ready` (`section_filled`).
- The parts around it: the sections that the image keeps (`kept_gives`), the loop over those of an object (`jobs_visited`), and the join of the workers' lists (`lists_joined`).
- `Corrected` holds if the list has each use of a DLL's data once (`corrected`, `Corrects`). Its rows reach the startup code (`corrections_written`, `corrections_read`).

**Left, and what each waits for:**

| Function | To prove | Waits for | Draft |
| --- | --- | --- | --- |
| `relocations::apply` in `bald-pe-image-relocations` | `Sweeps` and the hypothesis `list` of `swept_collected`, from the three parts above | A closure that lends `&mut work` with two lifetimes. Also [stream 146](#stream-146-pe-contents)'s theorem about `apply_section`, which waits too | None. The parts are on `main` |
| `write_imports` (jumps of i386) | The list grows by the address in each jump | `get_mut(..).context(..)?` beside a plain `.context(..)?`: the patch above | `verification/aeneas/ImageJumps.lean` on `claude/stream-142-writers`, for the Rust as it is. `loop_jumps` there is general. Its examples are in `held/new` |
| `LocalImports::write` (pointers for `__imp_NAME`) | It adds what `cell_adds` says | The same, and an associated constant of a type with a lifetime (`Locals::NONE`) | `held/LocalPointers.lean` on that branch is finished, but for a split-up version of the Rust that must not land. Move it to the original |
| `follow_aliases` in `bald-pe-pseudo-reloc` | The imported name that an alias leads to, which `reserve` needs | `HashMap::entry` with a borrowed key in a loop | None |
| `reserve` in `bald-pe-pseudo-reloc` | `Corrects`: each use once | An error about ending a borrow ("non-endable"), not reduced yet | None |

What the writers add must also lie outside of all input sections (`Link.Aside`), which [stream 147](#stream-147-pe-places) gives with the places.
`claude/stream-142-dump` has a Bald that prints its records, and the program that compares them with the claim. Its `dump/README.md` says how to run it.

**The other stages.** Each needs only its own statement in [PeLinkStages](../verification/PeLinkStages.lean). They meet in the records of [PeLinkBald](../verification/PeLinkBald.lean): `Selected` for
what is read and chosen, `Assigned` for addresses. Streams 143 to 149 have the others.

| Stream | Stage | Takes as given | Begin with | Size |
| --- | --- | --- | --- | --- |
| A. Base relocations and corrections | `Rebased`, `Corrected` | `Selected.Fits`, `Assigned.Fits`, C's proof about one relocation | The lists that the other writers add, above | Medium. This stream goes on with it |
| B. [Imports and exports](#stream-143-pe-imports-and-exports) | `Imported`, `Exported` | `Selected.Fits`, addresses of sections. It gives those of slots and jumps | Import libraries of the older kind, and which definitions a DLL exports if nobody names any. The tables, their plans, the code and the choice between exports are proved | Medium |
| C. [Contents](#stream-146-pe-contents) | `Contents` | `Selected.Fits`, `Assigned.Fits` | `resolve_target` returns `Assigned.meant`. Each relocation type is proved | Large |
| D. [Places](#stream-147-pe-places) | `Places` | `Selected.Fits`, the kept sections | [What merges sections or adds to them](pe-link-claim.md#places), then the order of sections in an output section. It gives `Assigned.Fits` | Medium |
| E. [Liveness](#stream-148-pe-liveness) | `Keeps` | `Selected.Fits` | The walk, its start, its search for names, its table of weak names and the COMDAT roles of an object are proved. Left: that its tables have what the files say (`Lookup.Hears`) | Medium |
| F. [Selection](#stream-144-pe-selection) | `Call.load`, `Gathered.clashes` | H: what a file says. It gives `Selected.Fits.names` | The order of loading in `bald-pe-extract-queue`, then weak and COMDAT definitions | Large |
| G. [Tables, exceptions and resources](#stream-149-pe-tables-exceptions-and-resources) | `Tabled`, `Excepted`, `Resourced` | `Selected.Fits`, `Assigned.Fits`, D's order in tables, C's bytes | The rows of `.pdata`, then `_tls_used` and the load configuration | Medium |
| H. [Reading](#stream-145-reading-pe-links) | Arguments, libraries and objects | Nothing. It gives `Selected.Fits.same` and `Means` of the headers | Header options of `lld-link`, and the sections, symbols, relocations, COMDAT groups and weak names of objects are done, and so are members of libraries, how `.drectve` is cut into options, exports, `A=B` and `/aligncomm`, and which options count. The rest waits for stream 157 | Large |

F and H decide what the records of the others mean. A and B gain most from what is proved.

**Done when** each stage has a tested statement that follows from the claim's parts, and the first is proved about Bald. Both hold, and A is left.

## Stream 143: PE imports and exports

Paused since 2026-12-30, when [ELF became the focus](#elf-first). What is left is under "Next", with where to start.

Stages `Imported` and `Exported` of [the PE claim](pe-link-claim.md#stages). The writers of the tables are proved for the rows that they get.

**Proved:** for the entries that `bald-pe-export` gets, a loader finds exactly those exports (`table_reads` in [ExportRead](../verification/aeneas/ExportRead.lean)).
[PeLinkExported](../verification/PeLinkExported.lean) says which rows make `Exported` true.
Those entries are the ones that the claim asks for: `windows_ok` for the rules of LLD and `gnu_ok` for those of GNU `ld`, in [ChosenExports](../verification/aeneas/ChosenExports.lean).
`planned_windows` and `planned_gnu` of PeLinkExported make `Planned` out of them, if Bald reads the same requests as the claim.
For DLLs that export every definition, `windows_all` and `gnu_all` in [ChosenAutomatic](../verification/aeneas/ChosenAutomatic.lean) do the same, and `planned_all` of PeLinkExported gives
`Planned` if Bald finds the definitions of `Link.automatic`.
With `--kill-at`, [ChosenKillAt](../verification/aeneas/ChosenKillAt.lean) proves the names that are left and which export counts if several get one name, and `planned_cut` of
PeLinkExported makes `Planned` out of it for GNU `ld`.

For imports, `planned_grants` in [ImportGranted](../verification/aeneas/ImportGranted.lean) proves that Bald's plan and table give a loader exactly the imports in the list of needed ones, each in its own slot.
`planned_grants` in [DelayGranted](../verification/aeneas/DelayGranted.lean) proves the same for DLLs that are loaded late.
[PeLinkImported](../verification/PeLinkImported.lean) says what follows for the claim. By `imported`, the stage holds for links whose import libraries have records.
Libraries of the older kind, as `dlltool` makes them, have objects with pieces of the import table. `older_imported` in [PeLinkOlder](../verification/PeLinkOlder.lean) proves the
stage for them if the pieces of each DLL lie next to each other (`Pieces`), and rows from records can follow.

Each of these theorems has [an example](aeneas.md#examples-for-pe-files) from real links: a DLL with records of `windows.0.52.0.lib`, one import that loads late and five exports, and a
program with MinGW's `libkernel32.a`. The second showed that no file of Bald's met the premises of `older_imported`: it took the claim's `Contents` for the pieces too, which wants memory
that the program can write, since `dlltool` marks them so, but Bald's import table is read-only. The theorems now take `Stored`, which leaves the access out.
The claim is right about these links, since nothing needs the pieces: the addresses that it gets (`Image`) can leave them out, and those that `Pieces` and `Stored` get are others that have them.

The list of needed imports is proved in [NeededGranted](../verification/aeneas/NeededGranted.lean), the thunks in [ThunkJumps](../verification/aeneas/ThunkJumps.lean), and the code that loads
a late DLL in [LateCode](../verification/aeneas/LateCode.lean). Which uses lead to an import is not proved here: Bald refuses to resolve one without a slot as undefined, so a missing row
cannot make a wrong file.

The claim was wrong about names that are exported twice and about the DLL's own name. [It now has the rules of each linker](pe-link-claim.md#exports-that-are-asked-for-twice), and
random DLLs test them.

**Next:**

1. Which definitions `--export-all-symbols` exports. GNU `ld`'s rule for names and files is proved, without a change to the Rust ([AutoGnu](../verification/aeneas/AutoGnu.lean)). In this order:
   - `AutoExportFilter::allows` with the options (`--exclude-libs`, `--exclude-symbols`, `--exclude-modules-for-implib`, a version script). The root is `crate::filter::_::allows` in the entry
     `pe-auto-export`, whose models for `rsplit` and `strip_suffix` do for its strings too. The claim's side is `isAutomatic` in [PeLinkMeaning](../verification/PeLinkMeaning.lean).
   - LLD's rule (`default_allows_for`), against `lldReserved`. It waits for `ends_with` with a string in the Aeneas fork (stream 157 has the reduced program).
     Until then the root `allows` needs `default_allows_for` in `opaque`.
   - `add_all_symbols` in `bald-pe-write-exports`: that it asks the filter for each definition that counts and for no other. Then `windows_all` and `gnu_all` give the rows.
   - `decorate_targets` there: the decorated names of targets on i386.

   Until all of this is proved, `shared` in [pe_link_claim.py](../verification/pe_link_claim.py) compares Bald, GNU `ld`, LLD and the claim on every name that the rules know.
2. What `imported` takes from the layout. That a table in the file gives the claim's view its imports and exports is proved
   ([ImportLoaded](../verification/aeneas/ImportLoaded.lean), [ExportLoaded](../verification/aeneas/ExportLoaded.lean), [DelayLoaded](../verification/aeneas/DelayLoaded.lean), with
   [PeLinkLoaded](../verification/PeLinkLoaded.lean) for any linker), and that the slots, the handles and the functions with a row in the exception table lie in the parts that the plans have
   for them. Open: that Bald copies the table to that place and sets the directory, and the same for the code.
3. Import libraries of the older kind. Proved about Bald: which DLL an object belongs to and whether it is the front, an import or the end, by the names it has
   (`role_ok` in [PeImportRole](../verification/aeneas/PeImportRole.lean)), and that the pieces of a DLL are together in this order after the sort of stream 147, with the
   imports in the same order in both tables (`pieces` and `same_objects` in [PeImportPieces](../verification/aeneas/PeImportPieces.lean)).
   Then each entry and its slot have the same index ([PeLinkRuns](../verification/PeLinkRuns.lean)). Each slot in the file's view of such a DLL is then
   the section `.idata$5` of a member (`slots_held`). The rows that Bald adds behind them are proved too
   ([ImportMixed](../verification/aeneas/ImportMixed.lean)). Open: that `order` reads those names off the objects, that they fit the relocations that `Pieces` asks for, the layout
   between the sort and the addresses (stream 147), and the code that makes room for the rows (`merge_traditional_imports`). From the layout come `Slotted` in PeLinkRuns, which says that the
   members' slots follow each other, and the premises of `Behind.pieces`: `in_turn` in [PeOffsetsTurn](../verification/aeneas/PeOffsetsTurn.lean) places such sections one by one.
   Every ordinary MinGW link has such libraries.

**Takes as given** `Selected.Fits` in [PeLinkBald](../verification/PeLinkBald.lean) and the addresses of sections. **It gives** the slot and jump of each import record by the name of its symbol (`Assigned.slot`, `Assigned.jump`).

**Done when** both stages are proved about Bald, given the chosen definitions and the addresses.

## Stream 144: PE selection

`Call.load` and `Gathered.clashes` of [the PE claim](pe-link-claim.md#stages): which library members are loaded, and which definition each name has.

[PeQueue](../verification/aeneas/PeQueue.lean) says what the queue of `lld-link` does in plain Lean, and proves that the Lean linker's queue loads the same members
(`drains_same`) if Bald's description of the files fits them (`Setting.Describes`). [pe_link_claim.py](../verification/pe_link_claim.py) checks when fallback names count,
and what the linker's own names mean.

[walk_ok](../verification/aeneas/PeQueueWalk.lean) says that Bald's own walk (`walk_with_optional`) loads the members that this one loads, in the same order,
from the first file to the last alternate name. This covers what Bald does in large links:

- Many members, objects or libraries that are queued next to each other are taken together by every worker ([take_many_ok](../verification/aeneas/PeQueueLibraries.lean)).
- Of an object of the command line Bald only reads the names that the objects before it don't have ([ahead_ok](../verification/aeneas/PeQueueAhead.lean)).
- A round over the alternate names only looks at those that the last round can have changed ([next_ok](../verification/aeneas/PeQueueQuiet.lean)).

It assumes

- that Bald's records say what the files do (`Record`, `Indexed`), and that a library's members define the names that its index lists (`World.True`);
- that the loader gives what a member says for any name that the member defines, and leaves out only names that the walk has met (`Loads`). For an import record, Bald puts the name that asked for it
  first, so the order of the names is left open. The loader is `bald-pe-extract-member`;
- that nothing is resumed from an earlier pass, no member is banned (Bald retries a link that way if a member would define a name of the command line again), and no member exports
  anything that an earlier pass noted for it;
- that the least number wins if workers write to the table of `first_places` at the same time (`fetch_min`; the [catalog](../scripts/crates-aeneas-pe.toml) has the model).

ARM64EC is left out.

These can be true together. [walked](../verification/aeneas/PeQueueWitness.lean) runs the translation on a small link with an alternate name and two libraries, whose members Bald loads,
and applies `walk_ok` to it. [joined](../verification/aeneas/PeQueueJoinExample.lean) runs the Lean linker's selection on the same link, which loads the same members.
On 2026-12-30 a build of Bald that checks what `World.True` and
`Loads` say of each loaded member found nothing wrong in 112 links of real programs, with one thread and with four, nor in made-up links of 2,600 files that take members, objects and libraries together.

The Lean linker's selection loads the files of this walk, in the same order ([selects_same](../verification/aeneas/PeQueueJoin.lean)).

**Next**, when the work on PE links goes on:

1. The rest of the choice between COMDAT copies, and the order for GNU `ld`, both below. They wait for fixes in the Aeneas fork.
2. The loader (`Loads`), and the state after the command line itself, from which both start.
3. Duplicates, and then `Selected.Fits` as a whole. [Stream 148](#stream-148-pe-liveness) has the alternate names and what weak names mean in the link.

[The WebAssembly proof of the load order](wasm-link-claim.md#the-order-of-the-files) shows one way. A member that is loaded for a name which a later object defines
[is left out](pe-link-claim.md#names-of-linkers) (`Resolved.choose`).

**Weak names** (`bald-pe-weak`), for links that aren't called `ld`: [names_chosen](../verification/aeneas/PeWeakAll.lean) says that the table of all files' weak names has the fallback that the Lean linker's
rules choose, if they don't refuse the name's aliases. Its parts:

- [insert_keeps](../verification/aeneas/PeWeakKept.lean): when an alias takes the place of the one that its name has (`Wins`), and [chooses_same](../verification/aeneas/PeWeakRule.lean): the Lean linker ends with the same fallback.
- [insert_imported_ok](../verification/aeneas/PeWeakLists.lean): which aliases are left out because an import record defines the name (`Skips`).
- [objects_ok](../verification/aeneas/PeWeakRead.lean): `add_objects`, which the symbols of the output come from, does this for the weak names of the files' symbol tables. The garbage collector reads them with the same `Alias::at`.
- [insert_groups_gnu](../verification/aeneas/PeWeakGnu.lean): in a link called `ld` each name keeps its first alias.

Aliases whose fallback is a file's own symbol are in a second list, which has just the ones that names keep.
[agreed](../verification/aeneas/PeWeakExample.lean) shows for two files and an import record that the assumptions hold together.

All leave out ARM64EC. For MinGW's `ld.lld` nobody may define a fallback's name differently in another file: Bald asks for that, and the Lean linker goes by the file itself. Left are

- two places that Aeneas doesn't translate yet ([stream 157](#shared-parts)). `distinct` leaves out aliases that only repeat another one, from 4,096 aliases on: `Thins` assumes that it leaves out no others, and
  `thin_same` proves that this changes nothing. `stop_anti_chains` ends aliases to a name that is only an anti-dependency. Proofs for rewritten versions of both are on the branch `claude/stream-144-waits-for-157`;
- that `symbol_index`, `weak_external` and `symbol_name` give what is in the file (stream 145 has all three in `object_exact`), and what `nonzero_definitions` finds;
- the order of the names in `ordered`, which the output's symbols follow;
- what this means for the garbage collector ([stream 148](#stream-148-pe-liveness)).

**Copies of a COMDAT group** (`bald-pe-comdat-select`):

- [merge_ok](../verification/aeneas/PeComdatMerge.lean): of two copies, `merge_comdat` keeps the one that `Claim.join` keeps, with the same rule from then on, for every name but `ld`.
  [The claim](pe-link-claim.md#names-of-linkers) says which rules go together.
- [follow_ok](../verification/aeneas/PeComdatFollow.lean): an associated section stays exactly if the section at the end of its chain does (`resolve_comdat_associations`).

ARM64EC and links with Microsoft's code generator (`msvc_ltcg`) are left out. Left are `select_comdats_policy`, which finds the copies of each name, and `select_with_displaced`, which gives `Leaves` to
[stream 148](#stream-148-pe-liveness). Aeneas doesn't translate either yet ([stream 157](#shared-parts)).

**The order for GNU `ld`** (`bald_pe_extract_scan`): it reads an archive's index from front to back, and again while the members that it loaded ask for more. So of several members with a name, a member
gets the next one after itself, and only if there is none an earlier one. Until 2026-12-30 Bald took the first one always, and a static DLL with `std::thread` had 73 objects fewer than GNU `ld`'s. On thousands of random
links Bald now loads what GNU `ld` loads, except where an ordinary object defines an `__imp_` name. If only weak
definitions lie behind the member that asks, GNU `ld` goes back to the front of the archive for a strong one. Until 2026-12-30 Bald didn't, and used the weak one. What is different:

- GNU `ld` passes over `__imp_x` for the rest of the visit if `x` is defined when it comes to the entry, though a later member asks for `__imp_x` itself. Outside a group such a link fails. Bald loads the member.
- Bald walks once more for automatic imports, and asks for their `__imp_` names at the start of the command line. The order of the objects can differ then.

The proof waits on the branch `claude/stream-144-scan`. Its `PeScan*` modules say what GNU `ld` does as a row of looks at files (`Passes`). It is proved there that

- the Lean linker's search loads what such a row of looks says (`run_passes` in `PeScanRun`);
- Bald's loop (`walk::extend_with_retry`) does so too, in the same order (`walk_ok` in `PeScanWalk`), if its closures give the right next member for each name (`Right`), its lists hold what the files of the
  command line say (`Lists`), and the loader says what a member defines and asks for (`Loads`).

It waits for two fixes in the Aeneas fork ([stream 157](#shared-parts)): an iterator with a mutable borrow that is handed to a generic function, and a closure with a reference among its parameters that is handed on by `&mut`.
The branch has the correction for the translation (`stream-144/translation.diff`), and its loop is from before a retry was told which members were read (`Right.retry` needs that one more argument). When both are fixed:

1. Fill the entry `pe-extract-scan` in the catalog, which is on the branch, and give it mutants.
2. Prove `Right` of `Providers` (`resolve`, `arrival`, `after` and `after_weak` in `providers.rs`), which needs a third fix. [`Due.next_first`](../verification/LinkResolveReplay.lean) proves the same of the ELF scan.
3. Join the two: the Lean linker wants a member for a name that is asked for, or for its `__imp_` name. Links with automatic imports need the second.
4. Show with a small link that the assumptions hold together.

### Where stream 144 stopped

The work was paused on 30 December 2026. What has landed for ELF, with all assumptions, is under [stream 10](#stream-10-rust-equivalence), "Assumptions about the archive drain". In short: for a link in GNU mode without a linker
script or COMMON symbols, Bald's scan (`settle_in_scan_order`) loads the members that the Lean linker's own search loads, in the same order. That takes for granted what the parts below still owe, so it isn't a proof about a whole link yet.

What `scan_loads` and `tracked_loads` still take for granted, the most useful first:

1. The table of archive names (`Made`) and the rows of the members (`Inputs`, `Spelled`). [Stream 145](#stream-145-reading-pe-links) has the list.
2. `resolve_filtered` in [bald-resolve-extract-members](../crates/bald-resolve-extract-members/src/lib.rs) takes the entries away for which `DsoShadows::hides` says yes. [hides_exact](../verification/aeneas/ShadowHides.lean) proves
   what `hides` answers, also for `--as-needed`. But `resolve_filtered` doesn't translate (157).
3. The tables behind `hides`. `collect_dso_definitions` (what a library notes) and `dso_shadows` (the first file with each name) wait for 157, too. That a library of `--as-needed` which `hides` counts is one that GNU ld keeps
   belongs with [stream 141](#stream-141-the-claim-for-mach-o)'s ELF part.
4. That each record of Bald says what the Lean linker reads in the file (`Says` in [SystemLoads](../verification/SystemLoads.lean)). Stream 139 has objects, stream 150 libraries.
5. COMMON symbols, in the scan and in `Firm` of `SystemLoads`.
6. The trackers for tables with several shards, `DensePasses` and `GrowingPasses`. No link of the survey used one. The functions `allows` and `extracted` of `GrowingPasses` translate, and `tracks` in
   [GroupTells](../verification/aeneas/GroupTells.lean) is what to prove of them.
7. `Chosen.sameFiles` in [SelectionStage](../verification/SelectionStage.lean), the statement about files that the claim needs. It should follow from `scan_loads` and `Request.loads` once 1 to 4 are there.

For LLD mode, no statement covers `onepass::decide`, which decides the usual links.

| Branch | What is on it | What it waits for, and what comes next |
| --- | --- | --- |
| `claude/stream-144-lists` | `ListedRows`: the prepared list of one member says what its symbols say, and then the assumptions of `scan_loads` about symbols are enough (`list_exact`, `listed`), with examples and two mutants. The clean proofs compile with overflow checks. The official check hasn't run | Run it for `resolve-extract-pipeline`, then land the commit before the last. The last commit begins the loop over all members (`ListedChunks`). It has a `sorry`, was never compiled, and waits for 157: `is_some_and` with a closure that changes what it captures |
| `claude/stream-144-shadows` | `SeedShadows`: `dso_shadows` makes the table of first files. Its other commits have landed | Two fixes of 157. The proof is for a translation corrected by hand (`resolve-extract-seeds` in the catalog) |
| `claude/stream-144-scan` | The order of GNU `ld` for PE, described above | Three fixes of 157 |
| `claude/stream-144-waits-for-157` | The table of a PE link's weak names (`names_chosen` in `PeWeakAll`) | It is for a version of `bald-pe-weak` that was rewritten for Aeneas. Don't land the Rust. Move the proofs to the code on `main` when 157 translates `distinct` and `stop_anti_chains` |

**Takes as given** what stream 145 says of each file. **It gives** `Selected.Fits` in [PeLinkBald](../verification/PeLinkBald.lean): the list of objects, and what each name means.

**Done when** Bald loads the same members and chooses the same definitions as the claim, for all inputs that it covers.

## Stream 145: reading PE links

The other stages take for granted that Bald's records say what is in the command line and the files (`Means`). This proves it.

**Done:** the header options of `lld-link` and `link.exe`, one by one and as a whole command, and what the driver makes of them together with definition files and `.drectve`.
[The claim's document](pe-link-claim.md#from-the-command-to-the-headers) says what that takes for granted.

**Done:** [the symbols, sections, contents, relocations, COMDAT groups and weak names of an object](pe-link-claim.md#reading-an-object), and [import records and the headers of libraries](pe-link-claim.md#reading-a-library), for each file that both accept. [How `.drectve` is cut into options, which of them count, what `/export` asks for, `A=B` and `/aligncomm`](pe-link-claim.md#reading-drectve).

**Done:** which value `@feat.00` gives an object, and the name of each symbol. If a symbol declares a section, Bald makes the index and the list of COMDAT definitions a second time. Those are proved too.

**Stopped for [ELF](#elf-first) on 2026-12-30.** These parts wait for fixes in the Aeneas fork (stream 157 has a small program for each):

- **Definition files.** The proofs about words and statements are finished on `claude/stream-145-definitions` (entry `pe-definition`). They wait for a name clash that `map_or` causes.
  After that: sizes, versions, and `parse_module_definition` as a whole.
- **`/export`.** What it asks for is proved for the parts of the parser. Aeneas makes too much code of `export_spec`, which joins them.
- **The walk over a library** (`bald_coff_archive::walk`), which borrows inside a borrow. The headers of its members are proved. [ELF's walk](macho-link-claim.md#reading-archives) has its own proof.
- **Default libraries** (`next_pe_default_library`), whose value stands for a loop that might not end.
- **The options of `ld.lld` and GNU ld** (`handle_option` in [bald-args-parse-pe](../crates/bald-args-parse-pe/src/lib.rs)). A closure there has a mutable borrow and returns a string.
  `chain_exact` in [PeHeaderSwitch](../verification/aeneas/PeHeaderSwitch.lean) has GNU ld's switches already. What is missing for them on the side of the Lean linker is `Stands` in
  [PeLinkHeadings](../verification/PeLinkHeadings.lean) for jobs in GNU style.

Two things are left that don't wait: the lists of exception handlers and of `/guard:cf`, which `bald_pe_security::reserve` reads in a loop over threads, and the loop in `bald-args-pe-options` that
cuts an argument into name and value. Files of 4 GiB and more are left out.

**The ELF part (archives) has only begun.** The theorems about finding inputs, library scripts, script numbers, the machine of a library and the members of an archive all have examples now.
[Stream 144](#stream-144-pe-selection) needs the following from the reader and the indexes, the most useful first:

1. `Made` in [TableBuilt](../verification/aeneas/TableBuilt.lean), above all `gives` and `inside`: each definition that an index lists is in one part of the table, with the number of its member, and
   the entry of its name is there. `built_exact` makes `Built` from that, which every theorem about the scan takes for granted. The first step is `Routes::new` in
   [bald-resolve-extract-types](../crates/bald-resolve-extract-types/src/lib.rs). It waits for Aeneas: a constant with a lifetime, an empty array of borrowed values as a fallback, and a match on what a
   trait method returns. Then `add_default_version_aliases` and `build_table`.
2. Fields of `Inputs` in [ScanReplay](../verification/aeneas/ScanReplay.lean) about the rows of a member: `just`, `defs`, `writes` and `rows`. For `rows` it is enough that a row is a strong reference for
   each demand in order, with the entry of its name. What `resolve_filtered` takes away is stream 144's part.
3. `Spelled` in [GroupTells](../verification/aeneas/GroupTells.lean): how each row spells its name.
4. `listOf` in [ServeScan](../verification/aeneas/ServeScan.lean) gives a list with the same definitions and references as the rows of the member.

`ScanWitness.inputs`, `PairWitness.inputs` and `TableWitness.made` are examples that meet all of this.

**It gives** `Means` in [PeHeaderStage](../verification/aeneas/PeHeaderStage.lean) and `Selected.Fits.same` in [PeLinkBald](../verification/PeLinkBald.lean): that a file in Bald's list has the sections and symbols of the claim's.

**Done when** Bald's records of each input agree with the Lean linker's, for every file and command that both accept.

## Stream 146: PE contents

Stage `Contents` of [the PE claim](pe-link-claim.md#contents). [The table of stream 142](#stream-142-the-claim-for-pecoff) says what it takes as given. The session of this stream also had
[the GOT and the PLT of ELF links](#stream-146-the-got-and-the-plt).

**Stopped on 2026-12-30.** Everything that is finished is on `main`, and two branches wait for the fork.

**Proved:** the stage follows from what the writers do for each part (`Wrote`), `resolve_target` returns what a relocation means (`target_right`), and
[one field](pe-link-claim.md#one-field) gets the number of its rule and the list its base relocation (`field_fills`). A whole section is filled, and its list grows, as the claim asks (`section_filled`), if each relocation is `Ready`.
[Its place in the file is its own](pe-link-claim.md#a-section-in-the-file) (`job_placed`), which gives `Landed` for what the layout and the other writers owe (`Owed`).

**Waits for [stream 157](#shared-parts):**

- `apply_section` copies the bytes and runs the loop over the fields. A proof for the code as it is (`apply_wrote`, `filled`), with an example, is on `claude/stream-146-fill`, but was checked only with a stand-in for one function. Aeneas
  takes the closure in `is_some_and` that writes to a borrowed slice for one that can't. Translating the body of `is_some_and` instead fails too, since the closure's argument has
  borrows ("Nested borrows are not supported yet"). `is_some_and_mut` of the fork is for another case: it gives back what the option holds, not what the closure wrote. The stand-in is `someAndState`. To land it: use the real name, run
  `pe-image-relocations` in both modes, add mutants, and delete the last three lines of this stream in [without-example.tsv](../verification/aeneas/without-example.tsv), whose theorems the example covers.
- **To be undone on `main`:** `named` in bald-pe-resolve-target has a condition inside its branch for `Err(error)`. It was a guard, and was rewritten only for the proof (`target_right`). `claude/stream-146-guard`
  takes that back. Aeneas rejects a guard after `Err(_)` in the code of another crate ("There should be no bottoms in the value"). When the fork takes it, merge the branch and check `pe-resolve-target` again.

**Next**, in this order:

1. Bald writes only inside a section's own range (`Edited` in [PeLinkEdited](../verification/PeLinkEdited.lean)), which [the bytes that no section covers](pe-link-claim.md#bytes-that-no-section-covers) need. It
   follows from `Leaves` in `apply_wrote`, except for ARM64's thunks.
2. `Owed`: `apply` goes through every section in the file (stream 142), the places don't overlap (with stream 147), and later writers stay out of them.
3. What `ready_of` assumes of a real link: that Bald's record of each relocation and symbol is the claim's.
4. The narrow fields that MinGW's startup code corrects, and SECTION and SECREL to a number under the name `ld`.
5. Stubs for ARM64 branches that are too far, and pointers that the linker makes.

**Done when** the stage is proved about Bald, given `Selected.Fits` and `Assigned.Fits`.

## Stream 146: the GOT and the PLT

The words of the GOT and the PLT, and the processor features, as parts of the [contents of ELF links](#stream-126-contents). Items 2, 4 and 6 there say what is proved and what each part
needs. **Stopped on 2026-12-30.** Nothing is begun, except for what waits for the fork.

**Waits for [stream 157](#shared-parts).** Four faults of the Aeneas fork are in the way. The branch `claude/stream-146-got` has a small program for each in `for-157`, and a README that says which is which:

1. `context` on an option that holds a writable borrow. The quick writer of addresses (`got::write_addresses`) needs it. Its proof, `GotAddresses.lean` on the same branch, was checked only against a translation
   corrected by hand, and only with overflow checks. So it isn't proved yet. To land it: translate `output-content-tables` with the fixed fork, use the real name for `context_mut`, check both modes, and add an example, mutants and a
   line in [the list of crates](aeneas.md#small-crates-from-one-catalog).
2. `&mut ImageMut<'_>` in a closure or structure: `write_x86_64` in bald-output-dyn-tables and `write_iplt` in bald-output-synthetic.
3. An internal error (`mk_aignored`): the loops of `got::write`.
4. `map` on an option beside writable borrows ("Key already registered"): the start of `got::write`.

**Next**, in this order:

1. With 1, 3 and 4 fixed, `got::write`: it stores `first` and `second` of `Slots::stored` for each entry, and nothing else. That gives `GotStores.Put` for all entries. `GotStores`, `GotFilled`, `GotSpan` and
   `GlobalSets` are ready for it.
2. With 2 fixed, the writers of the PLT, joined with `PltCalls.delivers`, `PltCalls.stub` and `PltReach`.
3. That later writers leave the GOT, the PLT and the note with the processor features as they are (`bald-output-content` decides the order).
4. For the processor features: the rest of `merge` in bald-gnu-properties, which doesn't translate as a whole ("Cannot join branches with a non-fixed parent abstraction"). Nobody has reduced this yet.

## Stream 147: PE places

Stage `Places` of [the PE claim](pe-link-claim.md#stages). [The table of stream 142](#stream-142-the-claim-for-pecoff) says what it takes as given.
Paused on 2026-12-30 [for ELF](#elf-first), with everything finished on `main`. The session goes on with [the output sections of ELF links](#the-steps-between-the-binners-and-arrange).

**Proved.** `Packed.placed` in [PeLinkRoom](../verification/PeLinkRoom.lean) gives the stage from: first offsets that don't overlap, any number of steps, and addresses. [The table](pe-link-claim.md#places) names the
theorem for each function of Bald that gives offsets, takes a step or gives addresses. All of them are about Bald's own code. The table is the place to start.

**Owed,** in the order that seems best:

1. `destination` and `shift_but` in [bald-pe-placements](../crates/bald-pe-placements/src/lib.rs). They wait for the Aeneas fork (stream 157): a `match` on an element of a table of options, and a loop over `zip` whose
   second side is mutable. The branch `claude/stream-147-held` has proofs of both for loops written another way, `destination_ok` in PeMoves and `shift_but_ok` in PeStays. Adapt them to Bald's loops.
2. `runs::collect` in [bald-parallel-write](../crates/bald-parallel-write/src/lib.rs), which joins the lists of the objects, and `regroup` in
   [merge.rs](../crates/bald-pe-section-placement/src/merge.rs), which keeps neighbors together when sections merge. `regroup` waits for the fork (stream 157), which gives a closure of `Iterator::scan` ill-typed Lean. The branch `claude/stream-147-regroup` proves
   it for blocks cut by hand. Everything else in Bald's own version translates since the pin of 2026-12-30. With both, `all_ordered` and `once` say that no section is listed twice, and `Rows` follows for tables such as `.CRT`.
3. One theorem for the calls in `place_with_roots`, `merge::apply` and the driver after them: that they are these steps in this order, that the sizes of output sections change along with the placements
   (`Behind.merge` and `Between.put` in [PeAppend](../verification/aeneas/PeAppend.lean) with `join_step` and `shift_step` in [PeSteps](../verification/aeneas/PeSteps.lean)), and that nothing else moves a section.
4. A `Key.own` for each thing that the linker adds, with its offset and size: import slots, jumps, tentative storage, corrections, moved pointers, handlers. That is `Laid.Holds` in
   [PeLinkApart](../verification/PeLinkApart.lean), and stream 149 gets `Clear` from it. The addresses of slots and jumps serve stream 143 too.
5. `RowTable` in [PeLinkRowsKept](../verification/PeLinkRowsKept.lean) for stream 149: where each `.pdata` section lies in the table of exception rows, without gaps.

Assumed for good: that `strongest` finds the most aligned member of a class of folded sections, and that threads write only the placements that they own.

**Done when** the stage and `Assigned.Fits` are proved about Bald, given the kept sections.

## Stream 148: PE liveness

Stage `Keeps` of [the PE claim](pe-link-claim.md#stages). [The table of stream 142](#stream-142-the-claim-for-pecoff) says what it takes as given.

**Proved:** [the walk](pe-link-claim.md#what-stays), also with several threads, starts with every root and every name that the command asks for and reaches all that
they lead to. The stage follows (`walk_keeps`). Its search for a name finds the section that the link means, if each row of its tables is right, and it notes each
symbol that a live section refers to (`walk_refers`), which stream 143 needs. What a section goes with in the claim, it goes with for Bald (`Right.parent` in
`PeWalkRoles`). `PeWalkExample` shows for a link of two objects that all assumptions of the stage can hold.

What the rows of the walk's tables mean (`Lookup.Fits`) follows from what Bald reads in the files (`Lookup.Hears.fits` in `PeLinkAlternate`), for weak and alternate names and the
names that the linker adds. A weak row has the fallback that counts in the link (`weak_table`, and `weak_table_gnu` for links called `ld`).

**Stopped on 2026-12-30** for [ELF](#elf-first). Nothing is begun. **Next**, by what is ready:

1. `Lined` in `PeWeakHeard`: Bald has the objects in the order of the link (stream 144) and reads their weak rows as the Lean linker does (stream 145 proves this
   for the readers, as `weaks` of `Object` in `CoffReads`). `weak_table` takes its result (`heard_tells`).
2. The other fields of `Lookup.Hears`. `definition` needs the choice among copies of a COMDAT group (stream 144) and `PeBindRows`. `objects` and `records` say that Bald's tables have
   every name that a file defines. `has` says that they have each `/alternatename` pair: `key_value` is proved (`DirectiveValues`), but Aeneas doesn't translate `alternate_names` and
   `firsts` yet. `kept` is proved (`keeps_pairs`).
3. `stop_anti_chains`, which changes the weak table after `weak_table`, for all links but those called `ld`. It waits for Aeneas too. [Stream 157](#shared-parts) has small programs for these.
4. `Graded`: that the choice among COMDAT copies leaves roles as they are, except for copies that lost. Stream 144 has that choice (`select_comdats`).
5. `Read` in `PeWalkRoles`, from what stream 145 proves of the reader. That a definition without a leader names its group after the section is proved
   (`PeLed`), if no symbol leads the section (`Alone`).
6. Weak names in links called `ld` with objects from link-time optimization or with automatic imports, which `insert_groups_gnu` leaves out.

**Done when** the stage is proved about Bald, given `Selected.Fits`.

### ELF: winners, COMMON and COMDAT groups

This is the part of stream 148 in [ELF names](#elf-first). Visibility and versions belong to stream 131. **Paused on 2026-12-30.** Nothing is begun beyond what is on `main`.

**Proved** for every kind of output, in both modes: after the walk over the objects each name has the definition that the Lean linker picks, and both drop the same sections with COMDAT groups.
[What this assumes](claim-stages.md#winners-common-and-comdat-groups).

**Next:**

1. Tentative storage that meets a library's definition (`bald-resolve-dso-commons`), so that `quiet` goes away.
   - LLD mode: `grow_exact` says what Bald does. Left: that `Claim.join` with the libraries behind the objects gives the same (`marked` in [SystemLinkLazy](../verification/SystemLinkLazy.lean) says which
     storage gives way). For hidden storage Bald's size can be greater, which the claim allows. Names that also have a weak definition in an object are outside the claim (`overtaken`).
   - GNU mode waits for the [Aeneas fork](#shared-parts). Stream 157 has a reduced program for functions that take `&mut Resolution`, such as `simple::bind`: a mutable and a shared borrow with one lifetime,
     the shared one inside a type argument. `replay::bind` doesn't finish in 400 seconds, `late::enlarge` has nested borrows and compares addresses, and `references::after_gc` has mutable borrows inside shared ones.
   - In GNU mode the Lean linker lets [a library's weak variable replace storage](claim-stages.md#selection) in a step after the collection of sections (`Fate.lend`, 2026-12-30). Left: a theorem that `references::after_gc` decides the same,
     and `fills` and `replacer` of the short description ([stream 158](short-dynamic.md)).
   - If a variable of the program has the name of a function in a library, or the other way round, the file may export it or not since 2026-12-30 ([the rule](link-claim.md)).
2. The names that the walk leaves open: which library defines them. Stream 141 has which libraries stay.
   Aeneas translates all of `bald_resolve_bind_undefined::classify` since the pin e9982048, so what `Handled` ([BindFinish](../verification/aeneas/BindFinish.lean)) assumes about `pending`, `bind_all` and the uses of lost definitions can be proved now.
3. From the finished table to `Chosen.home` in [SelectionStage](../verification/SelectionStage.lean), with the names that the linker defines.
4. The Lean linker refuses two strong definitions if one left with a dropped COMDAT copy (2026-12-30). Left: `ClashesFor` could ask Bald to refuse them, too. Several `Driver*` modules distinguish its cases.
   Also, a name that a linker script assigns and two objects define strongly, which GNU ld, LLD and Bald refuse. The claim leaves scripts out.

## Stream 149: PE tables, exceptions and resources

Stages `Tabled`, `Excepted` and `Resourced` of [the PE claim](pe-link-claim.md#stages). [The table of stream 142](#stream-142-the-claim-for-pecoff) says what it takes as given.
Paused since 2026-12-30, when [ELF became the focus](#elf-first). This session then took a part of ELF, which paused on the same day:

- **On `main`:** `startup routines`, `names of the linker` and `protection` of [stream 126](#stream-126-contents) follow from what the layout stage states and from the assumptions that each theorem names. That Bald's layout
  meets that stage is for 147 and 156. For static programs, what `.rela.iplt` has to hold (`StartupTable.Calls`) gives `startup relocations`, `written words` and `resolvers`. For the PLT, the unwind records that Bald adds are
  right once the layout has settled. That Bald writes such a table and settles the layout is not proved ([stream 127](#stream-127-unwinding-and-startup), "Next" 2 and 5).
- **Waits for the Aeneas fork** (157 has a reduced program or a command for each), in this order: `write_iplt` in `bald-output-synthetic` and `static_ifunc::write` in `bald-output-dyn`, which give `StartupTable.Calls`; `finish` in
  `bald-layout-assign-finish`, which gives `ResolverHome.own` for each resolver; `settle` in `bald-layout-settle`, which gives `FrameReused.Settled`; `gnu_value` and `table_value` in `bald-layout-linker-names`, for `__rela_iplt_start` and `__rela_iplt_end`.
- **Next after that:** `write_gaps` in `bald-output-code-fill` ([stream 126](#stream-126-contents), 6).

Of its branches, only `claude/stream-149-families` has something that `main` lacks and that somebody needs. See below.

**Proved** about Bald's code, given places and contents:

- [Exceptions](pe-link-claim.md#exception-rows): the stage, from the table before the sort (`exceptions_stage`), and that this table is right (`table_rowed`), from `RowTable`. What the linker adds has memory of its own (`Laid.clear_added`).
- [Tables of the C runtime](pe-link-claim.md#tables-of-the-c-runtime): their order, the handlers of i386 with the search for their names, and the word with the thread-local alignment.
- [Resources](pe-link-claim.md#resources): the merged tree and the join of all inputs.
- [Which bytes the writers touch](pe-link-claim.md#bytes-that-no-section-covers), so that gaps stay zero. The document lists those without a theorem.

**Waits for the Aeneas fork** (stream 157 has a reduced program for each). Land these when the fixes are on `main`:

- That no object with `.tls` or `.rsrc` sections is overlooked (`SectionFamilies`). The proof is finished on the branch `claude/stream-149-families` (`CoffFamilies`), but for a shorter match in `SectionFamilies::of` in
  bald-coff-index. Aeneas has to translate the original match of byte slices first. Then take the change to the Rust out of the branch.
- That each resource has the data of its input: `read` in bald-pe-resources-read has an `impl Trait` around another one whose type has a closure.
- The writers `write_imports`, `write_exports`, `Security::write` and that of the corrections for MinGW (`.context()` on an `Option<&mut [u8]>`), local import pointers (a constant with a lifetime),
  `zero_storage` and `zero_code_storage` (loops over borrows inside borrowed structures). The last two only write zeros, so it is enough that each byte stays or becomes zero.

**Next:**

1. `Holds` for [the table of exception rows](pe-link-claim.md#exception-rows): corrections, pointers that move with the image (`moves_held` has those of late DLLs), and the tables with import slots and the linker's own functions have places of their own,
   from A and D. `RowTable` for the same table from D and C: where row sections go, and that their fields are filled like any other.
2. `Link.Blank`: gaps in lists of functions are zero, from D and C (`shows_zeros`). The order is [proved](pe-link-claim.md#tables-of-the-c-runtime), given D.
3. The writers in the list above, and that their ranges are the places that the layout gave.

[PeLinkShown](../verification/PeLinkShown.lean) has a program by Bald that Lean's kernel takes for a finished file, for examples.

**Done when** the three stages are proved about Bald, given the places and contents.

## Stream 150: reading Mach-O links

The other stages take for granted that Bald's records say what is in the command line and the files. This proves it.

**Proved:** what Bald reads from an object stands for what the Lean linker reads: [sections, relocations and symbols](macho-link-claim.md#reading-objects) (`parse_ok`), and
options, hints, data in code and platforms (`parse_rest_ok`). Bald
[cuts sections](macho-link-claim.md#cutting-sections-into-pieces) only where the Lean linker does, and the pieces keep their contents, fixups and symbols (`read_split_ok`).
Both find the same members in an [archive](macho-link-claim.md#reading-archives), also a thin one (`members_ok`, `thin_ok`), for every format.
Bald's record of a [dylib](macho-link-claim.md#reading-dylibs) stands for the Lean linker's too (`read_dylib_ok`). Each of these theorems has an example.

**Paused since 2026-12-30.** Not proved on `main`: the command line, options in objects (`LC_LINKER_OPTION`), `.tbd` stubs, and which image `dylib_slice` takes from a universal file.
Finished proofs of these are on the branch [`claude/stream-150-record`](https://github.com/kevinheavey/bald/tree/claude/stream-150-record), but not about the Rust on `main`. They are about rewrites made for
them, and [such rewrites don't land](#streams-75-to-95-prove-an-elf-link). So none of this is proved about the readers that Bald ships:

| On the branch | Theorems | In place of, on `main` |
| --- | --- | --- |
| `bald-args-macho-words` with `-settings` and `-numbers`, a reader for the start of an ld64 command | `parsed_command_ok` | `handle` in `bald-args-parse-macho` and the loop of `bald-args-parser` |
| `bald-macho-tbd-lines`, one reader for YAML and JSON stubs | `stub_ok`, `tree_ok` | `yaml::parse_records` and `tbd_v5::parse_value` in `bald-macho-dylib` |
| `yaml::record` in `bald-macho-dylib`, and a loop of `graph::reachable` in `bald-macho-tbd-policy` | `record_ok`, `reach_ok` | `yaml::parse_records`, and `reachable` as it is |
| `bald-macho-autolink` | `requests_ok` | `autolinked_names` in `bald-macho-library-search` |
| `run_paths` in `bald-macho-dylib` | `run_paths_ok` | `binary_rpaths` in `bald-macho-tbd-policy` |
| `dylib_slice` in `bald-macho-fat` without `map_err` | `dylib_slice_ok` | `dylib_slice` as it is |

Tried on 2026-12-30 with the fork at e9982048c5 (`check-crates-aeneas.py --try --labels`):

- `binary_rpaths`, `dylib_slice` and `autolinked_names` translate as they are on `main`, so the proofs about these can move over now.
- `handle` and `parse_records` call `str::trim_matches`, for which Aeneas fails to extract the associated type `Pattern::Searcher`. `pub fn f(s: &str) -> &str { s.trim_matches('"') }` is
  enough. Without `--labels`, `parse_records` needs more than 12 GB.
- `parse_value`: "Found bottom while reading a place" at the pair `(compatibility_version, current_version)` in its loop.
- `reachable`: "Unimplemented" for `iter_mut().map(std::mem::take)` in `pending.extend`.

The rewrites are also faster, so they may be worth having for their own sake. Nobody has decided that. Instructions, compared with `main`: the reader of commands takes 26 % fewer for 19 words, and 63 % fewer
with 100 more options (`parse_cost macho` in `bald-args`). The reader of stubs takes 31 % fewer for one YAML stub of 2.7 MB, 38 % fewer for one with 300 documents, 15 % fewer for three large JSON stubs and 5 % fewer for 300
small ones. Both linkers agreed about 700 random stubs for three targets wherever both accept them, and Bald's old and new readers differed only in the umbrella and in the words of messages.

**Next**, each for someone who takes this up:

1. Move the proofs over to the functions on `main`, `run_paths_ok`, `dylib_slice_ok` and `requests_ok` first. The Lean side of the branch, which describes the lexer and tree of stubs and the options, stays as it is.
   [The branch's documents](https://github.com/kevinheavey/bald/blob/claude/stream-150-record/clanker-docs/macho-link-claim.md#reading-the-command-line) describe each theorem.
2. Three fixes that are only on the branch, since they are in the rewrites or their proofs: `-alias_list` with bytes in a comment that are not UTF-8, which Bald refuses. The Lean linker's reader of stubs: an
   architecture with a dash and an entry without architectures are errors in versions 1 to 3, the clients of any target may link, and Mac Catalyst takes what is for macOS only from libraries that
   the command doesn't name (`implicit`).
3. For stream 151: `input_section` of section `n` after `split_object` is the `k` whose `pieces[k]` has `n`, and `section_bytes` of a section of strings returns `size` bytes of `held`. `read_split_ok` says neither yet.
4. Needed libraries (`-needed-l`, `-needed_library`, `-needed_framework`) stay with `-dead_strip_dylibs`. Bald and LLD keep them, but the claim (`loads` in MachoLinkMeaning) allows leaving them out.
   `Options` and `Request` need to say which requests are needed.

**ELF: not begun.** This stream was to go on with [shared libraries as inputs](claim-stages.md#shared-libraries-as-inputs), and changed nothing there. First come the five theorems that
[without-example.tsv](../verification/aeneas/without-example.tsv) lists for 150, of which `Read.keys`, `exact_gives` and `map_keys` are named in the claim's documents. Then what is still assumed about
`Records`, `MapCell`, `join_runs`, `Concats`, `Arena` and `Casts`, and the join with the choice of names (122).

**Done when** Bald's records of each input agree with the Lean linker's, for every file and command that both accept.

## Stream 151: Mach-O fields

Stages `Cells`, `Fields` and `Bytes` of [the Mach-O claim](macho-link-claim.md#stages).

**Proved:** Bald finds, reads and stores the words that [optimization hints](macho-link-claim.md#optimization-hints) are about, for a whole object (`object_hints`), given that layout
puts code sections apart. `apply_relocs` leaves the bytes that the claim computes from the object file (`apply_is`), given
[what its tables have for each relocation](macho-link-relocations.md#balds-own-code). `Fields`, `Bytes` and `Cells` [follow for each piece](macho-link-relocations.md#from-a-section-to-the-claim),
given the tables and the bytes in the file.

All theorems of this stream have [an example](macho-link-relocations.md#from-a-section-to-the-claim). It is one small link: an object with two calls, two strings, a pointer and two differences.

**Waiting for stream 157:** three commits on the branch `claude/stream-151`. They split functions of Bald to get them translated. Once the fork takes the functions as they are on `main`,
move the proofs over to these, and land them without the changes in `crates/`:

| Commit | Theorems | Refused, as it is on `main` |
| --- | --- | --- |
| Prove that Bald's Mach-O thunks and known addresses are right | `thunks_arrive`, `islands_are`, `thunk_beside`, `tells` | `Planner::extend` and `route` in `bald-macho-thunks`, `KnownAddresses::new` |
| Prove that Bald's Mach-O stubs and cells are where its tables say | `names_placed`, `stubs_placed`, `owned_placed`, `stubs_written`, `stubs_lead` | `addresses::resolve` in `bald-macho-link-image` |
| Prove which Mach-O sections Bald fills in | `job_is` | `relocate` in `bald-macho-finish-relocate` |

The other commits of that branch are on `main` in another form. `MachoKnownCells` there has the part of `tells` that doesn't depend on the split.

**Left after that:**

1. The bytes in the file: that nothing but thread-local offsets (proved), hints (proved) and dyld's pointers changes a section after `apply_relocs`. For this `relocate` has to translate.
2. That the lists of stubs and cells have every name that needs one, once, and that selector stubs lead to their selectors (`Passes`, `Assigned.Written`).
3. Joining these with the records of streams 141 and 150, for a whole link. What an object has [follows from reading it](macho-link-relocations.md#from-a-section-to-the-claim) (`MachoRelocRead`). A strong definition is the one that its name stands for (`strong_home`, from `Chosen`).
   Left are that Bald's table has each weak name and that dead stripping leaves the names that are used (`Owes`), and what the placements owe: `Parted`, and `Shown`, that the image has the strings that Bald gave a place.

**Done when** the three stages are proved about Bald, given the addresses and the chosen definitions.

**ELF part, paused on 2026-12-30:** this stream also proves the loader's relocations of [stream 126](#stream-126-contents), items 1 and 2 there. About Bald's own code, for x86-64, it is proved that these
functions write exactly the relocations that their tables ask for and change no other byte: `write_iplt`, `write_ifunc_records`, `write_imports_and_ifuncs` and `write_relr` (`output-dyn-relocs`), and
`got::write_relative` (`output-dyn-records`). The tables themselves are hypotheses: that the GOT, the dynamic symbols and the list of copies are right for the link, that the sections have
room, and that `bytemuck` gives the three numbers of a relocation (`Casts`). Nothing is proved yet about `write_dynamic_impl`,
which calls the writers, so also nothing about the whole section `.rela.dyn`.

[RelaTable](../verification/aeneas/RelaTable.lean) has what the next writer needs: `Holds` for a table in the file, and `Ends.loop` and `Ends.bind` for loops that write one. [LoaderImports](../verification/aeneas/LoaderImports.lean)
shows how to use them. `tls::write_impl` waits for stream 157: the fork stops at `let [first, second] = slots.records(entry)?` with "Could not read a borrow". Stream 157 has a program of ten lines
that shows it.

## Stream 152: Mach-O pointers, exports and startup

Stages `Pointers`, `Exports` and `Starting` of [the Mach-O claim](macho-link-claim.md#stages). [The table of stream 141](#stream-141-the-claim-for-mach-o) says what is taken as given.

**Proved about Bald's Rust:**

- Bald [asks dyld for the pointers that the claim wants](macho-link-claim.md#pointers-for-dyld), each once, and its cells lead to their symbols (`pointers_right`). For the
  older tables, that goes up to what dyld finds in the file. For chained fixups it ends at what bald-macho-chained is given.
  Each theorem of this stream with assumptions has [a small example](macho-link-claim.md#pointers-for-dyld) in which they hold together.
- [Which names it exports](macho-link-claim.md#exports), with addresses and flags (`listed`, `exports_right`), also under aliases (`MachoOfferChains.added`).
- [Which initializers it takes](macho-link-claim.md#initializers), in what order, and that dyld runs them so from the offsets that it writes (`initializers_right`).

**Stopped here on 2026-12-30** for [ELF](#elf-first). Two branches have what can't land. In this order comes next:

1. **`Encoder`**: that dyld finds in the chains what bald-macho-chained was given. `pointers_right` assumes it for chained fixups, so for them it is not a proof about the finished file. Aeneas can't translate `build_impl` yet, and
   [stream 157](#shared-parts) has small programs for the four reasons. The branch `claude/stream-152-waits-for-157` has the proof for another form of that code
   (`describe_reads` in `MachoChainedWhole.lean`, from `MachoChainedPlan.lean`, `MachoChainedSpread.lean`, `MachoChainedTable.lean` and `MachoChainedReads.lean`). Move it to `build_impl`, without the changes in `crates/`.
2. **The inputs of `same_of`**, which proves from [what reading, selection and layout say](macho-link-claim.md#pointers-for-dyld) that Bald's relocations stand for the claim's pointers:
   the names (`Named`), what the link finds for symbols (`Sound`), and where cut sections go (`Lies`). `MachoRelocRead` and `MachoRelocPlaced` of stream 151 have parts of the last one.
3. **The entry point** in `Starting`. `resolve` in bald-macho-link-image chooses it: the program's own definition, or a library's stub. It has to be translated as it is. The branch
   `claude/stream-152-entry` has a proof for that choice in a function of its own (`MachoEntry.entry_right`, `knows_of`), an example, and mutants. Then `header_asked` of stream 154 leads to the file.
4. **Exports**: who gives [what `listed` and `exports_right` take as given](macho-link-claim.md#exports) (`Offering.Fits`, `Announced`, `Aliased`).

**Done when** the three stages and the cells of `Assigned.Written` are proved about Bald, given what the table lists.

## Stream 153: Mach-O unwinding

Stopped since 2026-12-30, when [ELF became the focus](#elf-first). Nothing waits on a branch.

Stage `Unwinding` of [the Mach-O claim](macho-link-claim.md#stages). [The table of stream 141](#stream-141-the-claim-for-mach-o) says what is taken as given. The crates are `bald-macho-unwind-write`, `bald-macho-unwind-table` and `bald-macho-unwind`.

**Proved:** [the whole stage](macho-link-claim.md#unwinding) for the table that `unwind_info` returns (`UnwindImage.unwinding`), given where Bald put
sections and cells, and what the finished `__eh_frame` has. Bald's list of the records in that section is proved (`UnwindListed.frames_run`), and so is what it takes from the objects'
compact records (`UnwindSuits.suits`), given [how it cuts sections and a few facts about compilers' output](macho-link-claim.md#unwinding).
All theorems have an example. The one for the whole stage is [a small link](macho-link-claim.md#a-small-link), which the other Mach-O streams can use too.

**Next:**

1. The records of `__eh_frame`: that those of the image are the objects' records of the functions there (`Bald.Keeps`), and that each object's part can be read by itself (`Apart`).
   For any linker that moves records and fills in their pointers, [the unwinder reads what the Lean linker took from the object](macho-link-claim.md#unwinding) (`Frames.Read.reads`), and
   `Bald.framed` gives `Framed` from that. What is left is about Bald:
   - Its records stand as `Frames.Stands` asks. [`UnwindPruned.pruned`](aeneas.md#mach-o-unwind-tables-and-frames) has the places of the kept records, their lengths, the way to the CIE and the bytes
     that stay, and `UnwindAccepted.spans_read` says that both linkers see the same records. `StandsFrame.first`, `table` and `StandsCie.person` come from
     [the fields with relocations](macho-link-relocations.md), after `implicit.rs` in `bald-macho-eh-prune` has given a relocation to each distance that has none.
   - `UnwindPad.padded` joins the parts, and may lengthen the last record of each. `Keeps.only` and `reads` allow for that (`pad`).
   - Which functions count as alive (`Keeps.alive`). In `prune` of `bald-macho-eh-prune`, a record stays if the function that its first relocation names does. `pruned` takes this choice as given, since
     [Aeneas doesn't translate the function around it](aeneas.md#mach-o-unwind-tables-and-frames) yet.
2. Give `UnwindSuits.Linked` from `Selected.Fits` and `Assigned.Fits`: where cut sections went, that a merged function's twin keeps its record, and the cells of personality functions.

**Done when** the stage is proved about Bald, given what the table lists.

## Stream 154: Mach-O header and libraries

Stages `Asked`, `Libraries` and `Readable` of [the Mach-O claim](macho-link-claim.md#stages). [The table of stream 141](#stream-141-the-claim-for-mach-o) says what is taken as given.

**Proved about Bald's Rust:**

- [The header and all load commands](macho-link-claim.md#header-and-load-commands) are as `Asked` wants, given what the writer's input stands for (`header_asked`).
- [The libraries](macho-link-claim.md#libraries) are as `Libraries` wants (`libraries_right`).
  A library's place in the image is the one that `Assigned.Written` asks for (`places_right`).
- [The file can be read](macho-link-claim.md#reading-the-file), as `Readable` wants (`header_readable`), given what the stages for addresses and tables owe. The kernel accepts the
  signature (`signature_accepted`).

**Open:** [that `emit_parts` and `with_strings` pass the numbers on](macho-link-claim.md#reading-the-file) is checked by reading only.

**Done when** the three stages and the libraries of `Assigned.Written` are proved about Bald, given what the table lists.

## Stream 155: Mach-O liveness

Stage `Keeps` of [the Mach-O claim](macho-link-claim.md#stages): everything that kept things need is kept, with and without `-dead_strip`.
[The table of stream 141](#stream-141-the-claim-for-mach-o) says what it takes as given. The code is `bald-macho-live`, `bald-macho-live-roots` and `bald-macho-unwind-graph`.
Work on it stopped for ELF ([live sections](#elf-first)), and has been paused since 2026-12-30.

**Proved** ([What stays](macho-link-claim.md#what-stays)), with examples for all of it:

- The walk marks everything that marked atoms refer to, in parallel, and from that follows `Keeps` (`kept_all`). The assumptions held in all real links of the corpus.
- The walk starts with the claim's `Link.root` and `Job.asked` (`Starts.roots`, `Starts.asked`), and each name leads it to the atom with the definition that the link chooses (`Agrees.leads`).
- A kept function with a compact unwind record keeps its exception table and personality function (`Walked.Closed.compact`, one half of `Starts.handlers`).
- What the walk takes as given of an object (`Parts.Reads`) follows from what is proved of reading and cutting it (`reads_of`).

**Next**, in this order:

1. Functions with a record in `__eh_frame`, the other half of `Starts.handlers`. Branch `claude/stream-155-frames` has most of it, compiled in both overflow modes.
   Take `MachoLinkFramed.lean`, `MachoUnwindFrames.lean`, `MachoUnwindNamed.lean`, `MachoCutReads.lean` and their lines in the catalog from it, and rename the first, since `main` now has another module of this name.
   Its other changes are early versions of what is on `main`.
   `Walked.Closed.framed` and `Walked.Closed.handlers` in `MachoLinkFramed.lean` give the stage from what the walk does (`Walked.Follows`) and what Bald has of each record (`Framed`).
   `turn` in `MachoUnwindFrames.lean` says what one turn of the loop in `index_eh_frame` does: the relocations of a record and of its CIE go to its function. Missing are:
   - the loop over all records from `turn` (`Reads`, `Chain` and `Follows` there are meant for its statement; keep in the invariant that the map has each earlier CIE with its relocations),
   - that `bald_eh_frame_read` gives the records in the bytes, as `next_record` in [UnwindFrames](../verification/aeneas/UnwindFrames.lean) proves in another entry,
   - `Walked.Follows` from `Frames` in [MachoLiveStep](../verification/aeneas/MachoLiveStep.lean), as `unwinds` does it for compact records,
   - `Framed` from `ObjectFile.explicit` and `implicit_pairs` of `bald-macho-eh-prune`, which gives fields without relocations a pair,
   - mutants and an example. [The small link](macho-link-claim.md#a-small-link) has two such records.
2. `read_walk_ok` (`MachoCutReads.lean` on that branch): `reads_of` for Bald's Rust. It is a corollary of `read_split_ok` and waits for an example of that one, which stream 150 owes.
3. That sorting relocations keeps the first at each address (`Orders`). `ordered_relocations` needs models for `is_sorted_by` and `chunk_by`.
4. `Agrees.crosses` from `other_is` (stream 151), `Agrees.common`, `Agrees.made` and `Plain`. [What the walk assumes](macho-link-claim.md#what-stays) says what they mean.
5. The other assumptions about files (`Fits` in [MachoLinkRooted](../verification/MachoLinkRooted.lean), `Knows` in [MachoLiveStage](../verification/aeneas/MachoLiveStage.lean)) from `CutFrom` and `Held.Means`.
6. Without `-dead_strip`, nothing but weak copies and literals is left out (`bald-macho-coalesce`).

**Done when** `Keeps` is proved of Bald's Rust from `Selected.Fits`, and its hypotheses hold on the real links of the Mach-O tests.

### ELF live sections (82)

Paused since 2026-12-30. Nothing unfinished is on a branch. [What is proved](link-reference.md#live-sections) ends in `GcDrives.sound`, which assumes `GcDriven`: a list of what the driver, `bald-gc-mark`,
does between the proved functions. The entry `gc-mark` of `scripts/crates-aeneas-elf.toml` translates all functions of section GC from the driver's crate, so theorems about the driver use the same definitions as those about its parts.

| Field of `GcDriven` | From the shipped driver |
| --- | --- |
| `orders`, the groups of sections with SHF_LINK_ORDER | **Done:** [armed_groups](../verification/aeneas/DrainedGroups.lean) |
| The groups of unwind records, `silent` | What the groups keep is done, by the same theorem, and [handed](../verification/aeneas/HandedTables.lean) gives its `Held` for each file, once `prepare_gc` has made the tables of targets. [silent](../verification/aeneas/SilentFrames.lean) proves the field for unwind sections that a static link accepts, where a CIE has no relocation and an FDE only that of its function. Left: that `section_bytes` and `relas_for` give the section as the reference reads it, and sections whose names only begin with `.eh_frame.` |
| `marks`, the calls of `gc_early`, `gc_drain` and `gc_finish` | The calls of `gc_drain` are done: [drained](../verification/aeneas/DrainedGroups.lean). `prepare_gc` and `gc_finish` don't translate yet |
| `scan`, `pinned` | `precompute` and `precompute_pipelined` make the tables of all files, if the cache has none of them: [precomputed](../verification/aeneas/AssembledTables.lean), [pipelined](../verification/aeneas/PipelinedTables.lean) and, in the terms of these fields, [handed](../verification/aeneas/HandedTables.lean). Left: the files that the cache has, and `prepare_gc`, which makes the tables of targets and `referrers` |
| `ring`, `roots`, `marker`, `selected`, `defined`, `marked`, `entry` | Wait for `prepare_gc` and `gc_finish` |
| `masked` | Both passes over all files are done: [swept_exact and followed_exact](../verification/aeneas/SweptFiles.lean). Left: that `sweep_gnu` drops no loaded section, and the order of the three calls in `gc_finish` |
| `collects`, `live` | `file_pre` adds the companions in COMDAT groups to the candidates that its scan notes (`file_made`). Left: that the result is `collects` |

Every theorem of the entry `gc-mark` has an example. They share the two small files of [AssembledTablesExample](../verification/aeneas/AssembledTablesExample.lean).

**Next**, in this order:

1. The rest of `silent`: `AllAccepted` in [SilentFrames](../verification/aeneas/SilentFrames.lean) from an object that the reference reads (`records` in `LiveSources`).
2. Tables of files that the cache has (`Fine.cold` in [AssembledTables](../verification/aeneas/AssembledTables.lean) assumes that it has none), and roots from metadata, exports and dynamic lists
   (`kept_metadata_targets`, `exported_section_roots`, `dynamic_list_roots`).
3. `prepare_gc` and `gc_finish`, once they translate. Then put the theorems together to `GcDriven` for the shipped driver, for every kind of output, and look at the links in `Aside` (`-u __start_x`, `--wrap`).
4. Examples for the theorems of `gc-edges` that [without-example.tsv](../verification/aeneas/without-example.tsv) lists.

Stream 157 has four small programs that stand for what Aeneas rejects: `chunk_by` with a `map` after it (`StartStop::referrers`), `split_off_mut` in a `filter_map` (`prepare_gc`),
an `if` between two borrows in the closure of `then` (`gc_finish`), and a function that spawns itself in a scope (`drain_pre`).

Marks are atomics, and a translated load returns the same value every time. So a hypothesis that a whole translated marking returns would leave out nearly all links. State what the driver hands over
instead, and leave the calls that mark open (`opaque`).

## Stream 156: Mach-O addresses

Stages `Laid` and `Places` of [the Mach-O claim](macho-link-claim.md#stages): each kept piece has an aligned place of its own in a section that may hold it, and sections and segments lie as the claim asks.
**Paused since 2026-12-30.** All that is proved is on `main`. The branches below hold what waits for Aeneas.

[The table of stream 141](#stream-141-the-claim-for-mach-o) says what it takes as given. It gives the other streams `Assigned.Fits`.

**Proved:** [atoms get places apart from each other](macho-link-claim.md#addresses) in their sections, and sections in their segments, aligned as they ask (`append_keeps`, `stack_bands`).
Merging on one thread gives each atom one place, in a section with the names that `section_names` gives, and the table of places agrees (`settle_is`). The claim allows that section (`names_in`, `kind_in`). Folded atoms share the place of another (`folded_is`).
Layout gives every output section an address apart from the others, and only makes sections larger and more aligned than `merge` left them (`layout_is`).

**Temporary split, to be undone:** for these proofs, `merge` in bald-macho-section-merge and `layout` in bald-macho-layout were cut into smaller functions. That goes back once Aeneas takes the originals, which are on
branch `claude/stream-156-original` (715c690c62). The commit on top of it, bd8982c023, is a form of `layout` without the first two problems below, only to try Aeneas on.
A link takes as many instructions either way (strip: 890.53 million). With the Aeneas commit e9982048 and `core::ops::try_trait::Residual` excluded, both nearly
translate whole. Stream 157 has a small program for each of these but the last:

- a structure with a borrow of a borrow and a mutable borrow of the same lifetime (`LayoutRequest`): "Unreachable"
- a loop that returns early, and `?` later on a call that takes a borrow from inside another one: "Unexpected return"
- a closure within a closure that puts a borrowed name into a map: "Internal error"
- a loop that keeps what a function returned from a structure with a borrow: "Can not join values which contain ended borrows"
- a type of the crate with the name `Ordering`: "Name clash"
- all of `layout`, also without the first two: "There should be no bottoms in the value". Cut off behind `let chained`, Aeneas doesn't end.

**Next:**

1. The original code with these proofs moved over to it, as soon as stream 157 has fixed the six problems. Take the Rust from 715c690c62. The wording of three rare errors is the original one on
   `main` already.
2. The list of atoms that `merge` places has each kept atom once. That is proved (`MachoOrder`, `MachoList`) for a version of `bald_macho_order_file::order` and `merge` that was rewritten for the proof, on branch
   `claude/stream-156-list`. Move the proofs to the original code. Orders from a profile are open.
3. The merge with many threads, which large links use, gives the same places. Branch `claude/stream-156-threads` has a rewritten `parallel.rs` and proofs of its first steps (`gather_is` in `MachoGather`, most of
   `MachoJoin`). For the original, Aeneas needs vectors of `(usize, &mut [T])` in closures ("Nested mutable borrows are not supported yet").
4. What the linker adds between merging and layout, such as stubs and common symbols, leaves the atoms where they are. Then `Assigned.Fits` follows.
5. Pieces that unwinding needs: `put`, `goes` and `room` of `Sits`, and `merged` of `Linked`.

**Done when** both stages and `Assigned.Fits` are proved of Bald's Rust from `Selected.Fits` and the kept pieces, and the hypotheses hold on the real links of the Mach-O tests.

### The ELF part

Since 2026-12-30: segments, RELRO, the thread-local block and the values of symbols. [Stream 125](#stream-125-layout-for-all-kinds) says what is proved.

- All 68 theorems about them have an example. Those about a whole link use the one of `OutputWitness`, two objects with code, data, `.bss` and a COMMON symbol: `NamedRowExample`, `ValuedExample` and
  `HeaderClaimExample`. `LayoutImageExample` has a PIE with thread-local data and RELRO.
- `HeaderClaims.Supplied` could not hold for a link with a symbol table. It asked that the stage return exactly the files that `Made` allows, and `Made` leaves the contents of the symbol tables open. So `HeaderClaims.claim`
  said nothing about such links until 2026-12-30. Now the stage returns one of these files if there are any. `HeaderClaimExample` shows it for a link without symbol tables.
- `OrdinaryStage.Plain` was false for a static program without a GOT whose `.data.rel.ro` has only zeros. It now says just that no protected bytes come behind protected zeros. Bald sees to that with
  `store_relro_zeros` (`OrdinaryOrder.stored`), but the proof that this gives `Plain` is open: it needs the order of `.data.rel.ro`, `.dynamic`, `.got` and `.got.plt` in the table of GNU ld's script.

**Next** (not begun): `Carried` in [LayoutFinished](../verification/aeneas/LayoutFinished.lean) from the driver: `OrdinaryRoute.link_route` gives the addresses and RELRO, and `LayoutHanded` the LOADs, headers and
notes. `finish` in bald-layout-assign-finish ran out of 15 GB of memory in Aeneas with the pin e9982048.

## Not planned

AMDGPU, LTO compilation and PDB files are outside this roadmap. Add streams
here if that changes, instead of starting another document.
