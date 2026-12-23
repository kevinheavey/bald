# From input relocation tables to dynamic relocation bytes

`verification/DynScanImage.lean` checks a source ET_REL file and a linked ELF image together. Its command supplies an architecture, ordering mode and addresses for the input data contribution and the GOT. The source determines the symbol references, target types, addends and order of demands. The checker predicts the ordinary synthetic records before opening the output. It then checks dynamic names, indices, definitions, the full relocation table in file order and implicit words on REL targets.

## Conservation

For every successful `Scan.verify`, the Lean theorem `Scan.verified` proves

```
number of decoded rows + number of GOT references
    = number of input relocations + number of distinct GOT keys
```

This holds for arbitrary accepted list lengths. The algorithm has no check for this equality. The proof derives it from the scanner, backend and GOT allocation rules.

| Module | What Lean proves |
| --- | --- |
| `DynScan` | The projected dispatch reaches the specified scanner on each of 21 targets. Section routing, absolute-site retention, IFUNC lookup, push and direct-word rules have the stated Boolean conditions. For arbitrary target hooks, a successful loop partitions its input into a unique ordered trace. The heads and consumed tails reconstruct the input exactly. A consumed dynamic global contributes a relaxed import. |
| `DynScanInput` | `source` identifies each row with its physical table and ordinal. `origin` derives the input bounds, byte order, offset and symbol/type decomposition from successful parsing. `scanned` certifies the allocated section and trace. |
| `DynScanSynthetic` | Demand coalescing preserves the first lookup for every key and leaves no duplicate keys. Slot placements are disjoint, including across GNU PPC32's mid-table reserved header. Producer rules cover ordinary and addended global GOT entries, missing-slot errors, duplicate COPY owners and aliases, IFUNC descriptors and extra PowerPC GOT resolvers. Ordering preserves the multiset of file and generated records. |
| `DynScanFlow` | Each accepted data reference produces a record at its input place. Each accepted GOT reference produces an allocation demand. The first demand determines its final slot and reference. Local-relative and global slots partition the allocated slots, and every ordinary slot contributes one generated record. |
| `DynScanImage` | The decoded requests are a permutation of the generated streams, with every ordered record matched by ordinal, site, symbol, type and addend under the wire encoding. REL checks include reading the target word through the image mapping. |

## Source and scope

[Aeneas](aeneas.md) translates the dispatch, scan loops, layout reservation and synthetic record writers. `ScanPaths.lean` checks the scanner chosen for each of the 21 architectures, including the RISC-V width and PowerPC ABI arguments. It checks both flavors of GOT reservation and the section, symbol, IFUNC and import branches against `DynScanMir.lean`. It follows materialized Boolean joins, swaps successors and checks an altered flag test. `DynBackendRefines.lean` proves the underlying GOT reservation counts and checks the production m68k classifier because the named relocation constant is test-only.

For a consumed relocation, the trace checks distinguish retaining a dynamic
import from recording the section and offset of a deferred reference. They
exercise both effects together and separately. During import collection,
they check that looking up references from non-allocated sections and
extending the import list require section GC, a non-allocated input and
nonempty candidates. The lookup receives the negated LLD flag. Its result,
the presence of these inputs and the symbol classification are assumptions.

The [shared-library checker](system-link.md#comparing-other-linkers) handles strong, untyped,
unversioned undefined names from retained DWARF under GNU section GC.
Stripping the debug sections or selecting LLD removes this source of
imports. A definition in another object still supplies its address to the
debug field. These references never keep runtime sections alive, and
allocated imports still require a provider.

### Deferred TLS diagnostics

[DeferredSites](../verification/aeneas/control/DeferredSites.lean) checks
the callback that reads each file's consumed sites and recovers two
decisions from [settle_surviving](../crates/bald-layout-shape/src/deferred.rs).
Given the symbol comparison and the result of looking up the section and
offset, the first decision selects the sites to report. The second reaches
the warning exactly when the list of reported locations is nonempty.
The checks also cover the file, section, offset and display limit passed to
`Locations::push` and the following update to `WeakUndef`.

[DynScan](../verification/DynScan.lean) proves `recordedSite` and
`warning` for arbitrary files and scan groups. A matching eligible
reference survives if its own file has no deferred consumed relocation at
the same section and offset. Keys are per file. Relocations sharing one
key in the same file have the same membership result.

[DynScanRefines](../verification/aeneas/DynScanRefines.lean) proves the
translated Rust collector increments the count at every push and retains
exactly the requested prefix when the count fits in `usize` and the
initial list fits the limit. Starting with an empty list, the production
limit of three preserves the warning decision for any number of sites
within that bound. The composition takes the eligible rows, symbol
lookups, scan results and order of the calls as inputs.

### Assumptions

The checks rely on the mapping of external results and site labels, the target hooks and the handwritten composition. The generic trace theorem checks a successful hook's consumption and output accounting. It does not establish the semantics of every instruction relaxation or Rust error path.

The byte-level checker handles one ordinary writable `.data` contribution with a regular symbol table, target-word absolute references and one ordinary GOT demand encoding per target. It handles local and hidden definitions, imported globals and preemptible data exports in shared outputs. It expects the simple import-then-export dynamic index assignment and verifies it against the image. SH4 data addends come from the input words. The accepted GOT path assumes ordinary untagged address slots keyed by input symbol index. The checker verifies their dynamic records. Instruction patching, static GOT displacements, multi-file resolution, script placement, overflow of host computations and general section classification are outside this input model. The other synthetic producer rules take allocated slots, resolver values, COPY ownership, selected aliases and loader membership as inputs. The COPY and IFUNC replays start at that interface.

## Reproduction

After the Lean modules have been built and made available on `LEAN_PATH`, run from the repository root.

```sh
scripts/check-aeneas.sh /path/to/aeneas
python3 verification/dyn_scan_native.py --linker "$PWD/target/debug/bald-elf"
```

* The class probe compares all 8,192 bytes of the production x86-64 fast classification table with an independent Lean decoder. This covers every combination of PIE, shared output, symbol tracking, overflow mode and absolute symbols, including the CODE_4 through CODE_6 families and unknown opcodes.
* For all 21 targets the generator creates pure data and mixed data/GOT inputs. The mixed inputs repeat three demands. GNU, LLD and LLD without combreloc give 122 successful links and 915 rows. Four PPC64 ELFv1 LLD combinations must give the ABI incompatibility diagnostic. The checker rejects 854 one-bit changes to source fields, output fields or implicit addends.
* Four further x86-64 links exercise two COPY aliases sharing a single owner and two local IFUNCs in each flavor. The check rejects an additional alias record and reversed resolver order for each flavor.
* Six x86-64 static LLD links cover a relaxed TLS call, a surviving call in the same section and equal offsets in different sections or files. They check both file orders and the first three displayed locations plus the remaining count for five surviving calls.
