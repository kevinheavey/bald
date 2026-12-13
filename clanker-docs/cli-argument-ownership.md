# Who owns each command-line word?

A filename, symbol or section name can begin with a dash. In `ld -o -mi386pep entry.o`, the output name must reach the linker intact. During an inferred Wasm link, `--keep-section --rsp-quoting=windows` names a section. Treating its name as a quoting switch could change how an entire response file is decoded.

This milestone covers argument boundaries and driver selection for GNU ELF, LLD ELF, GNU PE, LLVM MinGW, COFF, Mach-O, Wasm and Bald's automatic driver. The semantic parser still decides what values mean. The earlier [input selection milestone](cli-input-selection.md) covers GNU and Wasm library ordering and search.

## What the checks establish

| Check | Property and scope |
| --- | --- |
| Kani on group boundaries | From any valid group head, a word is an operand exactly when its distance from the head is between one and the arity, inclusive. The next group starts at the first unclaimed word or at EOF. The step uses arbitrary machine-sized positions and arities. Starting at zero and repeating the step gives a partition for any finite command line, given the arity of each head. A separate proof shows that cutting the slice at the last candidate preserves all earlier boundaries, including when the cut removes optional lookahead. |
| Kani on library paths | A sparse scan can restart at a candidate only when no possible predecessor reaches that position. The proof ranges over every command position, every possible owner and independent arities up to four, the largest pinned table entry. This covers overlapping potential owners and a cut near the start of the slice. |
| Kani on actual consumers | The iterator looks up Mach-O `-sectcreate` in the production table. It must return all three values even when each is spelled `--`, leaving the real search option immediately after the group. The group-boundary proof covers truncated input. The control scanner checks owned and unowned terminators using the exact arities for its small vocabulary. Another harness exercises the native parser scanner on `--export` with either `--` or `-m` as the symbol. The PE selector checks two conflicting visible emulations under both precedence policies. Its spelling and executable-name stubs apply only to the fixed corpus in that harness. |
| Finite-state table comparison | An independent unpacked prefix tree covers all 2,255 LLVM rows, the four driver tables and the merged native table. The checker compares accepting states, joined prefixes, operand counts and all 256 byte transitions out of every reachable state. It checks case folding and the absorbing failure edges. This checks the packed representation against the checked-in grammar and covers names of arbitrary length. |
| Semantic parser comparison | An observer compiled only for ordinary tests records which original words the production parser dispatches. The matrix checks the next reachable head after bare and joined options, PE prefixes and native extensions under eight personalities. Successful groups must resume at the same word as the scanner. An early diagnostic or information request can stop parsing before another word is dispatched. Those paths have no observed successor. |
| Drift checks | Workspace tests compare raw handler spellings and aliases to the LLVM, binutils, GNU PE and extension inventories. The GNU PE inventory has 71 entries. Tests also check target-specific option declarations, COFF slash-handler keys and the separate Wasm inventory. A new extension spelling needs a reviewed arity. The build rejects unknown LLVM arity codes. |
| Real links | The focused survey uses GNU BFD and the pinned toolchain's LLD drivers, the universal Bald binary and each standalone frontend. It exercises direct argv and response files, checks option-looking output names including a literal `--`, checks rejection of a missing final value, and inspects the Mach-O section payload and input symbol. GNU BFD 2.44 itself rejects `-o -mwasm32` in its early emulation scan. This case has a Bald-specific literal-filename assertion and a separate shared GNU parity case. |

Command-length induction is about the grouping rule. Translating every possible malformed value into the right diagnostic, correctness of response-file tokenization, the full set of positional option effects and binary generation are separate properties. The real-link checks sample those boundaries.

The response-expansion Kani harnesses in `crates/bald-response/tests/native_response_ownership.rs` run as `ld.lld` with POSIX quoting. They replace driver detection (`response_options`) and the Windows tokenizer with stubs that panic. So they say nothing about how an automatic `bald` chooses the quoting for its response files. That path had a bug: the first file read fixed the quoting, and a later file holding `/out:` selected lld-link without rereading the earlier ones. A Kani harness that kept the real expansion loop with modeled files, tokenizers and detection did not finish: CBMC lost track of the heap contents and explored every tokenizer and native-transport branch, past 10 GB in 10 minutes even for one concrete command. Instead, `automatic_response_files_share_the_quoting_their_command_selects` in `crates/bald-response/tests/environment.rs` runs the real code on every arrangement of up to three files (plain, colon-only and `/out:`) in three nesting shapes, with and without `LINK`: 168 cases. The code before the fix fails 36 of them.

## Reproducing the checks

```sh
python3 scripts/kani.py bald-driver-options
cargo test -p bald-driver-options -p bald-args-parser -p bald-args-pe-gnu -p bald-args-spelling -p bald-response -p bald-wasm-args
cargo build -p bald -p bald-elf -p bald-pe -p bald-macho -p bald-wasm
cargo run --release -p bald-test-support-cli-audit -- target/debug --ownership-only --work /tmp/bald-ownership-links
```

The survey accepts `--gnu-ld` and `--mingw-ld` for alternate binutils paths. The latter must default to x86-64 PE. A multi-emulation GNU ld can be invoked through a wrapper that supplies `-m i386pep`. The workspace suite runs the inventory and differential tests. The scheduled Kani workflow discovers the harnesses automatically.

For a mutation check, change the `-sectcreate` row in a disposable checkout from kind 7 (three words) to kind 6 (two). Run `cargo kani --tests -Z stubbing -p bald-driver-options --harness macho_section_creation_shields_every_operand`. With three literal operands, the returned group must still have length three.

The parser comparison also found a real GNU PE bug. The early scanner left the symbol after `--export` unclaimed. Replaying that spelling with the fix removed made Kani fail its operand assertion for the old scanner. The old GNU fallback exceeded the verifier's resources, so the replay substituted its independently tested result for that exact spelling. The proof of the corrected `--export` path runs against the production lookup.

## Scanner cost

Build the workload with `cargo build --release -p bald-driver-options --example ownership_cost`. The following example measures 100 invocations of the automatic driver. The workload measures startup scans and, for native formats, grouping the raw words.

```sh
valgrind --tool=callgrind target/release/examples/ownership_cost short bald 100
valgrind --tool=callgrind target/release/examples/ownership_cost long bald 100
```

On x86-64 Linux with Valgrind 3.24, the comparison used the same example on the pre-milestone tree (`4ffc93fa45`) with its former four-argument response scan API. Each cell is the change in retired guest instructions reported by Callgrind, including process startup. Short and long have three and 326 words, respectively. The LLVM MinGW cases include two additional words to select PE.

| Driver argument | Short | Long |
| --- | ---: | ---: |
| `bald` | −8.5% | −86.1% |
| `ld` | −58.8% | −98.9% |
| `ld.bfd` | −56.0% | −99.0% |
| `ld.lld` | −8.2% | −26.2% |
| `x86_64-w64-mingw32-ld` | −53.3% | −87.3% |
| `mingw` (ld.lld with PE emulation) | −11.2% | −28.6% |
| `lld-link` | −6.2% | −9.2% |
| `ld64.lld` | −8.2% | −28.3% |
| `wasm-ld` | −4.0% | −99.3% |

The long workload deliberately repeats library and output options. Common GNU spellings previously incurred a long-option search at each occurrence. Explicit Wasm can now bypass native target inference. End-to-end link latency depends on the input, target and host.
