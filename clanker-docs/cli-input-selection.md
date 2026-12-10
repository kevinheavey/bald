# CLI argument consumption and input selection

This milestone follows a command-line word from the option parser to the
ordered object or library that the linker sees. For example, in GNU mode
`--library -Bstatic` names a library called `-Bstatic`. It leaves the search
mode of the next input alone. Conversely, an actual `-Bstatic` applies to
subsequent libraries. A later `-L` can supply the directory for an earlier
`-l`. A Wasm library without an explicit search mode also depends on the
final output kind.

| Question | Evidence | Domain |
| --- | --- | --- |
| Which word does an operand claim? | Kani calls GNU `JoinedValues`, both GNU optional-value predicates and the Wasm parser's `operand` function. It checks the source of the returned operand and, for joined GNU and raw Wasm words, the unclaimed suffix. | Three GNU joined spellings and three possible next words. Both GNU numeric optional switches with any ASCII final byte after an empty, `0` or `0x` prefix. Wasm inline, separate, missing and joined-only cases over zero to three words from six spellings. |
| Which spellings use those rules? | Native tests run the early scanner against the binutils 2.44 inventory, plus required short options and unambiguous long prefixes. The Wasm detection probe observes the files emitted by the production parser for the independent LLVM-based role inventory. A test checks the inventory against named parser arms and aliases. | 228 GNU long names in both dash forms, bare and joined. 218 named Wasm spellings with four possible following words and four joined suffixes, plus joined prefixes, unknown options and the positional separator. These are token-boundary checks. An invalid value can still produce a diagnostic. |
| Do the right settings reach each input? | Wasm stores the positional mode with each input. Kani checks all six transitions from every search, whole-archive and lazy state with both final PIC values. The GNU parser test inspects actual file and library records, directory order and flags across push/pop. | 1,000 raw GNU command lines and 144 raw Wasm command lines. An additional GNU test checks the accepted parses from the option inventories, including Bald extensions, against the early scanner. The existing ELF scope and CLI proofs cover restoration and output-mode resolution in more detail. |
| Which candidate wins? | Both frontends call the same `find`. Kani checks the returned hit **and every probe before it** against an independent slot-by-slot oracle. A Unix proof checks the actual bytes of Wasm exact paths against LLVM append semantics. | All 64 availability patterns for shared, archive and exact candidates in two directories, either search policy and both name forms. Seven Unix path shapes with any lowercase final byte. The lookup callback's result is symbolic. ELF header compatibility, OS calls and cache invalidation are outside this proof. |
| Does this survive a real link? | ELF scripts inspect the resulting symbols, dependencies and executed images against GNU ld and LLD. The Wasm script links both Bald and LLVM against competing fixtures and checks the module bytes and the path each linker's reproducer recorded against a direct-file link. | ELF scope, bracket and mixed-CLI suites. 116 Wasm selections per linker on Linux cover directory priority, late search paths, final output kind, positional overrides, exact names, missing files and directory shadowing. |

The Wasm test fixture retains 235 exact option spellings from the pinned LLVM TableGen records, including joined delimiters, operand forms and alias targets. The inventory test compares them to Bald's 218 bare names. It accounts for 27 Bald-only names, 11 additional separate-operand forms and one LLVM-only spelling, `-i`, which Bald rejects. These checks establish naming, alias-family agreement and bare operand ownership. Each family's semantics requires separate evidence.

The library link survey exercises all 14 static/dynamic spellings with an opposite switch both before the winning switch and after the library. It also covers all joined and separate forms of the LLVM library and directory options, a Unicode archive name and, on Linux, `--library ::λ.a`. The latter must resolve the file named `:λ.a`. The survey uses both module bytes and the path in the reproducer to distinguish candidates.

A Kani harness checks the production lookup for every valid UTF-8 operand through four bytes, both search policies and both outcomes of the first shared-library probe. One directory suffices to observe both generated candidates. It checks the length and every byte of each name sent to the lookup callback, the call count and the result. At unwind 12 all three coverage probes were reached. The separate two-directory ordering proof supplies the availability matrix. Combining six symbolic bytes and two directories exceeded the verifier's memory limit here.

Two mutation checks exercise these boundaries. Removing `-dy` from both local catalogs still passed the catalog-to-catalog equality check, but the LLVM comparison reported the missing alias. Stripping a second colon from exact names in a disposable copy of the production lookup failed the Kani candidate-length assertion.

The two grammars have distinct separator semantics. In the GNU parser a
free-standing `--` ends processing. Bald's Wasm parser records the remaining
words as literal inputs. A `--` consumed by a preceding separate-value
option does neither.

The argument inventories, raw parser matrices and executable comparisons
are ordinary tests. Kani checks the production functions named above.
Arbitrary-length raw argv, response-file expansion, all path bytes on every
host and full filesystem behavior remain outside this milestone. The shared
library search covers UTF-8 names. ELF's separate native-byte lookup is
outside this proof.

## Running the checks

From the workspace root, with the pinned Kani version, run

```sh
python3 scripts/kani.py bald-input-selection bald-args-spelling bald-driver-options bald-wasm-args
cargo test -p bald-args-parser -p bald-args-pe-gnu -p bald-args-spelling -p bald-driver-options -p bald-wasm-args
cargo build -p bald-elf -p bald-wasm
python3 scripts/verify-elf-input-scopes.py --linker target/debug/bald-elf
python3 scripts/verify-elf-input-brackets.py --linker target/debug/bald-elf
python3 scripts/verify-elf-cli-contract.py --linker target/debug/bald-elf
python3 scripts/verify-wasm-input-selection.py --linker target/debug/bald-wasm
```

To compare the checked-in option fixtures with the upstream sources, put the four native TableGen inputs from the generator's LLVM revision in one directory. Supply the Wasm input separately from the Rust LLVM revision recorded in the Wasm fixture header.

```sh
python3 scripts/generate-driver-option-schema.py --check --source-dir "$native_tables" --wasm-source "$rust_llvm/lld/wasm/Options.td" --llvm-include "$llvm_include"
cargo test --locked -p bald-wasm-args --test llvm_inventory --test token_roles --test option_effects
```

The ELF executable checks use x86-64 Linux with GNU binutils and LLVM LLD.
The Wasm check uses Clang with the wasm32 target, llvm-ar and wasm-ld.
The workspace Kani job discovers harnesses under each crate's source and
test directories. See the [ELF CLI verification notes](elf-command-line-interactions.md)
for the pre-existing proof domains and independent image oracles.
