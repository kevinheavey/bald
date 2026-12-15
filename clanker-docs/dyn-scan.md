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

`dyn_scan.py --check` extracts seven development MIR graphs from three production crates. It checks graph digests, regenerates `DynScanMir.lean` in memory and requires each of 53 individual successor swaps to change the projection. The extractor follows normal switches and materialized Boolean joins. It also reads the architecture relocation constants and reserved GOT counts. The mapping of MIR conditions and sinks to Lean parameters, Python extraction, rustc, the target hooks and the handwritten composition remain trusted. The generic trace theorem checks a successful hook's consumption and output accounting. It does not establish the semantics of every instruction relaxation or Rust error path.

The byte-level checker handles one ordinary writable `.data` contribution with a regular symbol table, target-word absolute references and one ordinary GOT demand encoding per target. It handles local and hidden definitions, imported globals and preemptible data exports in shared outputs. It expects the simple import-then-export dynamic index assignment and verifies it against the image. SH4 data addends come from the input words. The accepted GOT path assumes ordinary untagged address slots keyed by input symbol index. The checker verifies their dynamic records. Instruction patching, static GOT displacements, multi-file resolution, script placement, overflow of host computations and general section classification are outside this input model. The other synthetic producer rules take allocated slots, resolver values, COPY ownership, selected aliases and loader membership as inputs. The COPY and IFUNC replays start at that interface.

## Reproduction

After the Lean modules have been built and made available on `LEAN_PATH`, run from the repository root.

```sh
python3 verification/dyn_scan.py --check
python3 verification/dyn_scan.py --linker "$PWD/target/debug/bald-elf"
```

* The class probe compares all 8,192 bytes of the production x86-64 fast classification table with an independent Lean decoder. This covers every combination of PIE, shared output, symbol tracking, overflow mode and absolute symbols, including the CODE_4 through CODE_6 families and unknown opcodes.
* For all 21 targets the generator creates pure data and mixed data/GOT inputs. The mixed inputs repeat three demands. GNU, LLD and LLD without combreloc give 122 successful links and 915 rows. Four PPC64 ELFv1 LLD combinations must give the ABI incompatibility diagnostic. The checker rejects 854 one-bit changes to source fields, output fields or implicit addends.
* Four further x86-64 links exercise two COPY aliases sharing a single owner and two local IFUNCs in each flavor. The check rejects an additional alias record and reversed resolver order for each flavor.
