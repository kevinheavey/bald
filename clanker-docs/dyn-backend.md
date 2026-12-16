# Dynamic relocation selection

The backend proof starts with an input relocation site, the symbol and layout information queried for that site, and the mode of the link. Its outputs are a skipped site, a packed place and addend, or a request for a dynamic relocation. `verification/DynBackend.lean` maps the requests to the file streams in `DynOrderInput.lean` and to the records in `DynWire.lean`. The namespace is `Relr.Dynamic.Backend`.

## What Lean checks

| Declarations | Claim |
| --- | --- |
| `opcode`, `typed_relative`, `tp_types`, `relative_width`, `unaligned_word`, `unaligned` | For all 21 targets and arbitrary input type codes, the projected Rust selectors agree with explicit architecture rules. These cover SPARC64 low-byte dispatch with secondary data retained, GNU PowerPC fields, unaligned SPARC64 words in both modes, and the x86-64 narrow absolute exception. |
| `weak_policy`, `symbolic_policy`, `local_base`, `global_base`, `tls_exclusion`, `excluded_ifunc` | The local, global, weak, preemptible, thread-pointer and resolver branches satisfy their stated guards. |
| `pie_policy`, `fixed_policy`, `resolver`, `lld_symbolic` | Selection follows the branch priority for position-independent and fixed images. In LLD mode, a misaligned SPARC64 absolute word uses `R_SPARC_UA64`. The PIE resolver request uses the resolver value and distinguishes PPC64 ELFv1 data relocation 248 from the descriptor code. |
| `packed_iff`, `packed`, `ordinary` | The RELR decision is equivalent to the mode, type, tag, effective alignment and two parity tests. A plain relative row has symbol zero and the target's relative type. The packed branch produces a place and signed implicit addend. |
| `signed64`, `fields`, `narrow` | Request construction preserves symbol, type, site and addend modulo the word size under the stated bounds. The ELF32 writer's rejection check agrees with the explicit narrowing conditions. |
| `selected`, `published` | Membership in each file lane is equivalent to a generating site and request. For a matching serialized table of fitting records from the lane, a decoded entry has such a source. |
| `tls_pair`, `tls_local`, `tls_descriptor`, `tls_local_tp` | Generic TLS slot selection gives the imported module and offset pair at consecutive word addresses, the local module policy, lazy descriptor routing, and signed local thread-pointer offset including the negated form. |

`DynBackendAuth.lean` covers AArch64 authenticated data and GOT addresses. `Auth.precedence` and `Auth.got_policy` check literal, imported, weak, undefined and canonical IFUNC cases. `Auth.unique` characterizes canonical lookup by existence and uniqueness of a distinct pointer, allowing duplicate agreeing aliases. `Auth.packable` and `Auth.exclusive` separate AUTH RELR from residual RELA using file backing, alignment, parity and signed 32-bit range. `Auth.late` gives the AUTH IRELATIVE record. `Auth.schema` proves that packing preserves the high 32 bits and writes exactly the low 32 bits of the addend. `Auth.stable`, `Auth.fallback` and `Auth.permanent` justify the layout acceptance conditions and show that a drop in packed count disables packing for every subsequent retry.

`DynBackendAuthPool.lean` joins these decisions to the relocation sorter. `Auth.accounting` partitions each candidate list into ordinary RELA, deferred resolvers, packed places and nulls. `Auth.complete` counts the sorted rows and packed places against the other contributions and all non-null sites, retaining multiplicities and respecting the input-only guard. `Auth.reaches` shows that each eligible residual RELA record survives the final ordering.

## Source correspondence

`verification/dyn_backend.py` obtains normal dev MIR from nine crates. It checks digests of 35 control-flow graphs and regenerates `DynBackendMir.lean` in memory. The scalar translator follows the typed helper arguments, assignments, promoted constants, comparisons, calls and switch edges. For larger file, symbol and TLS functions, the translator follows selected branches between named blocks. `dyn_backend_auth.py` does the same for 19 graphs in four authentication crates, including the high-word mask and relocation constants in `DynBackendAuthMir.lean`. Both checks require byte-for-byte agreement with the checked-in generated definitions. Swapping the successors of 30 ordinary and 25 authentication branches must change those definitions independently of the digest checks.

The trusted part includes rustc's MIR output, the Python translation, the mapping of Rust block inputs and sinks to Lean arguments and constructors, and the handwritten composition around those branches. A digest also detects changes outside the projected paths. A digest alone gives no semantic guarantee for those instructions.

The input contract includes scanned sites in file order, successful and in-range lookups, resolved symbol flags and values, allocated GOT and IPLT slots, placement after remapping, merge and relaxation results, file backing and effective alignment. Values used in nonwrapping address arithmetic must fit their Rust types. These theorems do not establish those inputs from arbitrary raw objects, cover every specialized scanning or synthetic record loop, prove allocation or error handling, or verify Rust compilation. The AUTH proofs concern selection, schema and retry policy. General bitmap encoding and execution of authenticated instructions are outside these declarations.

## Executable checks

After compiling the Lean modules and building the debug linker, run the following from the repository root with the compiled modules on `LEAN_PATH`.

```sh
python3 verification/dyn_backend.py --check
python3 verification/dyn_backend_auth.py --check
python3 verification/dyn_backend.py --linker target/debug/bald-elf
python3 verification/dyn_backend_auth.py --linker target/debug/bald-elf
```

* The ordinary probe compares 87,696 Rust classifications with Lean across 21 targets, GNU and LLD modes, eight address residues and 261 type codes. It invokes the library helpers and compiles the two private writer helpers verbatim. The link checks read both the input ET_REL object and the output shared library for each target. They compare local relative and external symbolic records, including implicit addends and SH4 input words. All 252 tested edits to input and output fields are rejected.
* The authentication probe compares 1,080 placed data record cases and GOT packing decisions, 250 retry combinations and 16 alias sets. Sixteen data links and sixteen GOT links cover both AArch64 byte orders, both modes and packing on and off. Data cases include signed range overflow. GOT cases cover local and imported objects and functions. The checker decodes the linked little-endian PC-relative loads to recover the GOT addresses in either byte order. It compares schema words, residual RELA bytes and the dynamic tags and address of a single packed place. All 328 tested output edits are rejected.

The probes and linked fixtures test correspondence on specific inputs. The quantified claims above apply to the Lean definitions under their stated hypotheses.
