# Bald issues in the LLVM LLD PE suite

The 329 ignored LLVM LLD cases expose **19 confirmed Bald issues across 22 fixtures**. The highest-impact finding is an out-of-image entry point in an executable that Bald reports linking successfully. The [case register](issue-triage.tsv) records an assessment and evidence for every ignored case.

| Assessment | Cases | Evidence |
| --- | ---: | --- |
| Confirmed bug | 22 | An invalid result, a supported operation that fails, or an explicit option whose demonstrated behavior contradicts its contract |
| Unresolved | 24 | The probe leaves a question about semantics, input validity, or the external toolchain |
| Reporting | 119 | A difference in diagnostics, verbose traces, or help output |
| Feature gap | 94 | An unsupported target or feature blocks the check, or a specific optimization or metadata filter is absent |
| Layout or encoding | 41 | The failed comparison pins an address, section order, record index, or representation |
| Linker policy | 26 | Bald applies a documented rule or the probe demonstrates a coherent alternative outcome |
| Environment or fixture setup | 3 | Tool selection, an available SDK capability, or an LLD-specific setup assumption changes the probe |
| **Total** | **329** | |

## Confirmed issues

| Area | Observed behavior | Upstream fixture |
| --- | --- | --- |
| PE entry point | A weak entry alias points to an undefined symbol. With /FORCE:UNRESOLVED, Bald writes entry RVA 0xC0000000 outside the mapped image. The defined-weak control and both reference outputs use 0x1000. | [entry-weak-external.s](fixtures/lld/test/COFF/entry-weak-external.s) |
| i386 entry point | /ENTRY:__ImageBase produces an undefined-entry error for ___ImageBase. The reference accepts the specified synthetic symbol. | [linkrepro-manifest.test](fixtures/lld/test/COFF/linkrepro-manifest.test) |
| Archive discovery | A working alternate name triggers /DEFAULTLIB from the extracted member. Bald fails to resolve a second symbol from that library when the second symbol's alternate target is undefined. | [alternatename-lib.s](fixtures/lld/test/COFF/alternatename-lib.s) |
| Unwind contribution order | The crtend contribution can precede data that belongs before the .eh_frame terminator. Bald emits 03 42 and 01 03 02 in the two probes. Reference emits 42 03 and 01 02 03. | [Suffix ordering](fixtures/lld/test/COFF/eh_frame_suffix_sorting.s), [archive member ordering](fixtures/lld/test/COFF/eh_frame_terminator.s) |
| COFF section grouping | A relocation to the declared empty .itest$4 resolves to the beginning of .itest. The reference places the declaration between .itest$2 and .itest$6 and honors its alignment. | [empty-section-decl.yaml](fixtures/lld/test/COFF/empty-section-decl.yaml) |
| MSVC section names | Bald strips the second-dot suffix from .ctors.N and .dtors.N in MSVC mode. The MinGW constructor table assertions pass. | [ctors_dtors_priority.s](fixtures/lld/test/COFF/ctors_dtors_priority.s) |
| Bare /INFERASANLIBS | Bald parses the option and then aborts with “directive requires a value.” The reference links the valid input. | [inferasanlibs.test](fixtures/lld/test/COFF/inferasanlibs.test) |
| Timestamp range | SOURCE_DATE_EPOCH=4294967296 silently falls back to the default timestamp. The reference rejects the out-of-range value. | [timestamp.test](fixtures/lld/test/COFF/timestamp.test) |
| Reproduction response file | /LINKREPROFULLPATHRSP writes an archive(member) token as a positional path. A second Bald invocation fails to open that path when replaying the response file. | [linkreprofullpathrsp.test](fixtures/lld/test/COFF/linkreprofullpathrsp.test) |
| Reproduction archive | The tar contains the type-server PDB and Natvis inputs but omits the file used for /PDBSTREAM:srcsrv. The fixture's file comparison after extraction fails. | [linkrepro-pdb.test](fixtures/lld/test/COFF/linkrepro-pdb.test) |
| Unreferenced input PDB | Bald validates a corrupt standalone PDB that no input object references and aborts the link. The reference completes the link with /WX. | [invalid-input-pdb.ll](fixtures/lld/test/COFF/invalid-input-pdb.ll) |
| PDB type servers | Two type servers with the same GUID cause an out-of-range CodeView type index and abort PDB generation, including when both type-server inputs are valid. | [Valid type servers](fixtures/lld/test/COFF/pdb-type-server-guid-collision-valid.test), [one invalid type server](fixtures/lld/test/COFF/pdb-type-server-guid-collision-invalid.test) |
| Missing precompiled debug info | An absent precompiled CodeView provider causes a fatal undefined synthetic PCH symbol. The reference links and issues LNK4099 for the affected debug contribution. | [precomp-link.test](fixtures/lld/test/COFF/precomp-link.test) |
| DWARF relocation to a discarded COMDAT | A relocation in .debug_info targets a local symbol in a discarded COMDAT and aborts the link. The reference handles the discarded debug reference and emits the image. | [reloc-discarded-dwarf.s](fixtures/lld/test/COFF/reloc-discarded-dwarf.s) |
| LLVM LTO subsystem inference | A bare x64 bitcode link that defines main fails with “subsystem must be defined.” The corresponding fat-object and native-code routes get past subsystem inference. | [fatlto.test](fixtures/lld/test/COFF/fatlto/fatlto.test) |
| LLVM LTO local DLL import | A dllimport function defined in a second bitcode input remains unresolved after code generation. | [lto-imp-prefix.ll](fixtures/lld/test/COFF/lto-imp-prefix.ll) |
| ThinLTO archive identity | Same-basename inputs in archives cause Bald's helper to reject the input with “Expected at most one ThinLTO module per bitcode file.” Both reference links succeed. | [Archive collision](fixtures/lld/test/COFF/thinlto-archivecollision.ll), [whole archives](fixtures/lld/test/COFF/thinlto-whole-archives.ll) |
| ThinLTO minimized input | Valid opt -thin-link-bitcode-file output is rejected with “Invalid function record” in the index-only object suffix replacement link. The rejection reproduces with explicit LLVM 23 libLTO. | [thinlto-object-suffix-replace.ll](fixtures/lld/test/COFF/thinlto-object-suffix-replace.ll) |
| LTO profile diagnostic control | /LTO-PGO-WARN-MISMATCH:NO still emits the hash mismatch warning to stderr. | [pgo-warn-mismatch.ll](fixtures/lld/test/COFF/pgo-warn-mismatch.ll) |

## Verification

The audit used Bald [6dea93c3f6](https://github.com/kevinheavey/bald/commit/6dea93c3f6), the LLVM LLD 23.1.1 fixtures, and LLVM tools and reference LLD 23.1.8 on Linux. The strict run preserved the upstream checks. On a targeted rerun, all 22 confirmed fixtures failed against Bald and passed against reference LLD. A scratch run recorded failing FileCheck comparisons and continued through later commands while their required exit statuses held. Targeted probes then compared PE headers, relocation targets, disassembly, PDB records, and reproduction archive contents. The matching LLVM helper and libLTO were selected explicitly for the LTO checks that needed them.

The register assigns each fixture one assessment for the strongest substantiated finding. For example, the ordinary ARM64 branch in arm64-dynamicbase.s reaches the expected rejection, and the ARM64EC and ARM64X branches are gated by missing target support. The 24 unresolved cases retain the question that the current evidence leaves open.

With the LLVM tools and Bald's LLVM helper configured as described in the [suite README](../README.md#llvm-lld), this command reproduces the weak-entry assertion in the original Rust suite.

```sh
BALD_REQUIRE_PE_LLD=1 cargo test --profile ci-test --locked -p bald \
  --test pe_lld_upstream -- --ignored test_entry_weak_external_s
```

Use llvm-readobj --file-headers to inspect the entry RVA in a retained output.
