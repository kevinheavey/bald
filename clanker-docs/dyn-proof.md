# From grouped archive inputs to published relocations

[DynProofInput](../verification/DynProofInput.lean) reads the root
objects, ordered groups of archives, snapshots of external members and
direct shared libraries. [Archive preparation](dyn-thin.md) checks each
map against member definitions. A root or member appearing twice has two
ordinals. Each group has a rank and each archive within it has its own
sweep start.

## Guarantees for accepted links

[DynProof.publication](../verification/DynProof.lean) combines successful
input and output checking with validation of the [retention MIR](dyn-mir.md).

* Executing that loop on the computed use and identity vectors yields
  indices whose names are the published DT_NEEDED list in order.
* Each import has a selected definition in an input library with the
  matching SONAME, physical symbol, version name and output requirement.
* The emitted records are a permutation of the translation of the live
  input references. The length equals the number of references, even
  with repeated symbols and addends. The emitted order has an exact
  decoding at each mapped output position.
* [DynProofRows.provenance](../verification/DynProofRows.lean) starts at
  an arbitrary output record and identifies a selected input occurrence,
  its parsed object, SHT_RELA section, in-range index and target slot.
  The address is the placed data base plus slot start plus the input
  offset. The result specifies the decoded record, including its addend.

The [underlying publication checks](dyn-link.md) also compare the data
payload and version words. This combines x86-64 shared links with
writable .data, R_X86_64_64 input sites, hidden object targets, direct
versioned imports and one public data export. It retains the 4 KiB layout
template and selection agreement check. The manifest supplies ordered
files and effective options. It does not reconstruct the invocation or
the filesystem from an output. LTO, arbitrary scripts, other relocation
families and general provider graphs have separate checks.

## Replay

Run from the repository root with the modules on LEAN_PATH.

```sh
python3 verification/dyn_proof.py --linker target/debug/bald-elf
python3 verification/dyn_proof.py --verify path/to/links.json
```

The first command creates 96 links in GNU and LLD modes with separate
archives, groups, thin and regular members, both orders, both retention
policies and explicit placement. It checks 1,056 records and rejects 648
changes to relocation data, provider order, roots, input bytes and
external snapshots. The second command checks supplied files without
linking them. Both commands ask the pinned Rust toolchain for the MIR.
The [reader](../verification/DynProofReplay.lean) uses a nonempty JSON
array. Paths are relative to the manifest's directory. Here is one
entry using the fixture names.

```json
[{
  "output": "combined12.so",
  "roots": ["entry.o", "extra.o"],
  "groups": [["m.thin.a"], ["n.a"]],
  "externals": ["m.o", "n.o", "dead.o"],
  "libraries": ["f.so", "a.so", "b.so", "l.so"],
  "forced": [],
  "lld": false,
  "whole": false,
  "report": false,
  "asNeeded": true,
  "start": null
}]
```
