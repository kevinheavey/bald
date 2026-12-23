# Coverage-guided fuzzing seed corpora

Each directory seeds the `cargo fuzz` target of the same name in
[`../fuzz_targets`](../fuzz_targets). Files from fuzzing and `cmin` are named
by content digest; keep those names opaque and never rename or edit them by
hand. `codecs/` is the exception: it holds small hand-written seeds with
descriptive names.

| Corpus | Boundary exercised |
| --- | --- |
| `parse_object/` | Full ELF object decoding |
| `scan_member/` | Lazy archive-member scanning, checked row by row against the full parse |
| `parse_archive/` | GNU and thin archive envelopes |
| `shared_object/` | ELF dynamic-object decoding |
| `cache_decoders/` | Persistent cache record decoders |
| `codecs/` | LEB128 reads and writes, bounded fixed-width reads, and cache length-prefixed blobs, checked against independent models |
| `pe_text_input/` | PE module-definition and export-directive parsing |
| `version_script/` | GNU version scripts, dynamic lists, and symbol classification |
| `pdb_codeview/` | PDB/MSF and embedded CodeView record decoders |
| `coff_structured/` | Valid COFF objects, compared field by field with what was written, plus structure-aware mutations |
| `wasm_input/` | Wasm object, archive-member, and shared-module parsers, with raw and structure-aware mutations |
| `coff_input/` | COFF objects, archives and import libraries |
| `macho_input/` | Mach-O objects, dylibs, fat files and TAPI text stubs |
| `linker_script/` | GNU linker scripts |

The `wasm_input` harness checks the full input both raw and framed, then uses
up to four offset/value pairs to edit each of four cached relocatable objects.
The structured cases preserve the module header. A lone offset flips one bit.

[`../seed-corpora.py`](../seed-corpora.py) builds candidate inputs with every
installed toolchain (ELF objects, shared objects and archives for each
architecture, COFF and Mach-O inputs through clang) and harvests linker
scripts, version scripts and module definitions from the test suites.
`--merge` keeps only candidates that add coverage. Rerun it when a format or
architecture gains support, or when the tests gain new script forms:

```sh
uv run --script fuzz/seed-corpora.py --merge
```

The same script regenerates [`../dictionaries`](../dictionaries) from the
parsers' own keyword and option literals. Pass a target's dictionary when one
exists; CI does:

```sh
cargo +nightly fuzz run linker_script -- -dict=fuzz/dictionaries/linker_script.dict
```

`pdb_codeview` needs leak detection off (`ASAN_OPTIONS=detect_leaks=0` and
`-detect_leaks=0`): a command-line PDB write forgets its buffers on purpose,
and the target builds its base PDB once, so LeakSanitizer reports that leak at
exit.

Run or minimize a corpus:

```sh
cargo +nightly fuzz run parse_object fuzz/corpus/parse_object
cargo +nightly fuzz cmin parse_object
```

Commit a new input only when it adds coverage, preserves a regression, or
survives `cmin`. The fuzz package is outside the workspace; `scripts/test-all.sh`
builds every target and runs the `codec_contracts` and `wasm_input` tests.
