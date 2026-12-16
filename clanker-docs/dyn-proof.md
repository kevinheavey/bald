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
template and selection agreement check.

The [command checker](../verification/DynInvocation.lean) takes the
argument vector passed to Bald and a flat inventory of named file bytes.
It uses ELF types, archive magic and group boundaries to build the job.
It rejects ambiguous names, an input used as the output, invalid groups
and unrecognized arguments. `predict` computes the plan, DT_NEEDED list
and version words before receiving any output bytes. `agreement` proves
that any two accepted images for that request agree on these results.
`publication` connects this prediction to the retention MIR and the
origin of every physical relocation.

This grammar covers the commands in the matrix below. It requires a flat
directory, direct filenames, the stated argument order, explicit driver
and retention policy, GC, both hash tables and a SONAME equal to the
output name. It allows the report and explicit data placement switches.
It assumes faithful capture and stable inputs. The matrix snapshots each
input before its first use and checks it again at the end. The original
role-based manifest remains available for the lower-level checker.
LTO, arbitrary scripts, other relocation families and general provider
graphs have separate checks.

## Replay

Run from the repository root with the modules on LEAN_PATH.

```sh
python3 verification/dyn_proof.py --linker target/debug/bald-elf
python3 verification/dyn_proof.py --commands path/to/commands.json
python3 verification/dyn_proof.py --verify path/to/links.json
```

The first command creates 96 links in GNU and LLD modes with separate
archives, groups, thin and regular members, both orders, both retention
policies and explicit placement. It checks 1,056 records and rejects 648
changes to relocation data, provider order, roots, input bytes and
external snapshots. The command checker rejects 576 additional changes
to arguments, inputs, placement and output names.

Once the matrix has finished writing the files and checking the input
snapshots, the command and role-based readers can run concurrently.
They share the retention MIR and read the same linked images. The
driver waits for both before removing the fixtures and fails if either
reader fails. A four-CPU run of the matrix took 116 seconds with the
readers in sequence and 72 seconds with them running together.

The two standalone modes each run one reader on existing files relative
to the supplied JSON file. All modes request retention MIR from the
pinned Rust compiler.
For `--commands`, use a nonempty array of objects with just `argv`
(excluding the executable name) and `files` (including external thin
members). For example, the first matrix entry has this form.

```json
[{
  "argv": ["--flavor", "ld.bfd", "--gc-sections", "--as-needed",
           "entry.o", "extra.o", "m.a", "n.a", "f.so", "a.so", "b.so", "l.so",
           "-shared", "--hash-style=both", "-soname", "combined0.so", "-o", "combined0.so"],
  "files": ["a.so", "b.so", "entry.o", "extra.o", "f.so", "l.so", "m.a", "n.a"]
}]
```

For `--verify`, use the role-based manifest.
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
