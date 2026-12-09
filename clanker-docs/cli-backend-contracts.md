# CLI effects at the backend boundary

The [argument ownership checks](cli-argument-ownership.md) establish which words belong to each option. This stage follows the entry option from the command line to the symbol or address used by the linker. It also checks which Wasm diagnostic survives when several requests conflict.

| Boundary | Evidence |
| --- | --- |
| Wasm spellings | A test assigns each of the 218 named spellings in the argument-role inventory to one of 89 primary effects. A duplicate or unclassified spelling fails the test. This measures inventory coverage. Each effect still needs its own semantic checks. |
| Wasm command line | The parser matrix runs 1,350 histories, interleaving two entry requests or operands with six output-mode sequences. It checks the exact symbol, output kind and relocatable-entry diagnostic. Cases include a Unicode name, an option-looking operand and an explicit empty name. |
| Wasm resolver | The existing Kani entry proof covers every valid UTF-8 name up to four bytes and symbolic changes of output mode. The diagnostic proof covers relocatable output with any combination of unstripped compression, a named entry, section collection and two worker errors, for every machine-sized error limit. It checks each message byte at every output position and the first position after the last message. The parser tests and wasm-ld survey exercise the actual worker operands and diagnostic text. |
| ELF | The image test reads the relocatable ELF header after two command-line entries compete with a script entry. Two script policy harnesses check explicit entry, script entry (including non-UTF-8 symbol bytes up to length four), and GNU versus LLD fallback with or without a replacing sections script. |
| Mach-O | The arm64 image test translates the file offset in the unique `LC_MAIN` command to a virtual address and compares it with the expected symbol after dead stripping. The same commands run against ld64.lld. |
| PE/COFF | Six histories exercise `/ENTRY` and `/NOENTRY`. The test reads the DLL header and checks for the chosen export RVA or zero. Bald's native personality lets a subsequent entry re-enable it. In lld-link mode, any `/NOENTRY` keeps it disabled. The reference lld-link receives the same six histories. |

The native image checks use concrete objects. The ELF harness starts with the parsed CLI state. It leaves script parsing and augmenting `INSERT` scripts to other checks. General positional effects, the remaining option families across drivers, and automatic format selection through final backend configuration remain open in the broader milestone.

## Reproduce

```sh
python3 scripts/kani.py bald-wasm-output-kind
cargo kani --tests -Z stubbing -p bald-args-state --harness explicit_elf_entry_overrides_script_entry_and_script_defaults --harness elf_script_entry_preserves_symbol_bytes
cargo test -p bald-wasm-args --test entry --test option_effects
cargo test -p bald --test elf_options_output relocatable_link_honours_an_explicit_entry
cargo test -p bald --test macho_option_outputs the_last_entry_operand_names_the_function_in_lc_main
cargo test -p bald --test pe_options_debug named_and_disabled_entry_requests_reach_the_pe_header
cargo build -p bald
python3 scripts/verify-wasm-output-kinds.py --linker target/debug/bald --reference wasm-ld
```

Use the pinned toolchain's LLD for the reference survey. The native tests require the target assembler and object inspection tools.

The full Wasm survey made 2,819 comparisons on this branch. In disposable checkouts, forcing a named entry to `main` failed the existing symbol proof, and moving worker errors after all output errors failed the new diagnostic proof.
