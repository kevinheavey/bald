# PLT sections without file storage

In LLD mode a script can assign a PLT section a virtual address and mark it `NOLOAD`. In the resulting ELF file the section has type `SHT_NOBITS`. Bald uses the virtual address when computing PLT instructions, GOT slots and relocations. The omitted stream has no bytes to copy into the file. Its nominal file offset can even coincide with a live stream. In GNU mode the [script validator](../crates/bald-layout-script-replay/src/validation.rs) rejects a `NOLOAD` host for these tables before emission.

## Checked claims

The definitions live under `Relr.Dynamic.Scratch`. The production entry point is `crates/bald-output-dyn-tables/src/plt.rs`. Its ordinary three-stream fallback is in `plt/nobits.rs`, and split IBT uses direct conditional writes in `plt/split_ibt.rs`.

| Lean module | Property |
| --- | --- |
| `DynScratch` | The plan allocates once per distinct section identity in first-use order. Aliased roles share the maximum of their requirements. Each payload fits, live section sizes fit, distinct scratch spans are disjoint, and the virtual size of an omitted section cannot inflate the allocation. Both passes visit each backed section exactly once. |
| `DynScratchCopy` | Copy-in and copy-back reproduce arbitrary byte ranges under the respective disjointness conditions. The final image preserves untouched bytes within live spans, including padding, and every file byte outside the live spans. All-omitted input returns unchanged. Failed range checks and payload errors leave the entering file unchanged. |
| `DynScratchX86` | For separate classic x86-64 sections, capacity and ordering imply the full writer's safety predicate for arbitrary symbol lists. `Plan.classic_image` gives the exact header and callable bytes, dynamic and loader words, initial lazy slot, and marked or unmarked ELF64 relocation for every indexed symbol in every backed stream. The proof uses scratch **offsets** with the original virtual **addresses**. Each stream's conclusion depends only on that stream being present. |
| `DynScratchSplit` | Split IBT bypasses scratch. The six independent output guards determine which writes survive. Removing guard annotations recovers the fully backed PLT program. Each enabled write is readable after execution when distinct enabled writes have disjoint extents. |

The file argument is the image entering the fallback. The caller can already have written a reserved GOT word or a TLS descriptor. Error preservation concerns this local operation. The proofs assume successful earlier checks, representable nonwrapping sizes and slice ends, successful allocation, and the usual semantics of Rust iteration, indexing and slice copies. The sum of scratch capacities is tested against the host limit. For nonnegative capacities this bounds every prefix. `Plan.classic_image` requires sufficiently long backed sections, disjoint live file spans, distinct role identities and initially zero reserved loader words in a backed GOT. General copy and frame proofs allow repeated section identities and arbitrary original bytes. A missing code or GOT stream carries no runtime dispatch guarantee.

## Correspondence checks

[Aeneas](aeneas.md) extracts the PLT routines and closures from `bald-output-dyn-tables`. `ScratchPaths.lean` evaluates the typed arithmetic and proves the three capacities and the per-section size in `DynScratchMir.lean` for arbitrary inputs on successful operations. It also checks routing, aliasing, copy guards, continuation after payload emission and all six split IBT guards, including independent successor reversals.

Mapping the loop inputs to the three roles, section identity to pointer equality and IBT payloads to the x86-64 byte encoder remains trusted. The program hashes detect other changes without establishing the semantics of every instruction.

After compiling the modules in the order `DynPltX86Image DynScratchMir DynScratch DynScratchCopy DynScratchX86 DynScratchSplit`, run from the repository root with their output directory on `LEAN_PATH`.

```sh
scripts/check-aeneas.sh /path/to/aeneas
python3 verification/dyn_scratch_native.py --linker "$PWD/target/debug/bald-elf"
```

The Rust probe calls the public PLT writer on 240 classic cases spanning all five identity partitions and eight omission masks, plus 96 split IBT cases covering all sixteen masks. Both use three symbol counts and both marking choices. The probe gives omitted sections large virtual sizes and out-of-file offsets, fills live spans with nonuniform bytes and compares all 152,064 result bytes with the Lean copy and payload queues. It rejects 704 edits to enabled split IBT writes. Thirty-six deliberately truncated files also check the invalid-range diagnostic and unchanged original bytes.

A second check exercises 56 real scripts and option combinations. In GNU mode all 44 cases with missing streams must reject the first omitted table by name and leave no output. The four fully backed GNU cases include split IBT and marking. In LLD mode all eight classic omission masks link. The replay reads section types, extents, virtual addresses and symbol indices from the twelve outputs, compares retained writes against the predicted bytes and rejects 76 edits. These comparisons exercise the specific linked fixtures. They do not extend the classic instruction proof to other architectures or to omitted retpoline and combined IBT instruction encodings.
