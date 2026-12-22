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

## Checking Lean and Bald together

The [joint checker](../verification/LinkReferenceDynamicPublication.lean)
takes the same command and file inventory as the command checker.
It predicts the selected archive members and passes their original
bytes and the library arguments to the [Lean writer](link-dynamic.md).
[Collection](../verification/LinkReferenceDynamicGcData.lean) preserves
the input section numbers and keeps exactly the reachable contributions.
Bald's placement comes from the command prediction. Each reader also
locates its data from the public export and checks the extent and
permissions. An explicit `--section-start=.data=0x7000`, for example,
can move Bald's data while Lean uses its own layout.

The [table check](../verification/LinkReferenceDynamicPublicationTables.lean)
matches dynamic symbols by name and requires a permutation of physical
slots. It compares type, binding, visibility, size and definition status.
Export addresses are relative to each image's data base. Each import
must retain the selected provider and version. Version numbers may change
between images. The mapped VERSYM words must preserve reserved indices,
the hidden bit and every group of imports sharing an index.

The [proofs](../verification/LinkReferenceDynamicPublicationProofs.lean)
connect the retention MIR to Lean's DT_NEEDED entries and recover each
selected definition from its provider's bytes. For every Lean RELA row
they recover a live input occurrence, SHT_RELA section and entry. The
entire translated list must be a permutation of the native records.
Site offsets within the payload, relocation kinds and import addends
agree. A local relative addend moves by the change in data base, modulo
2^64. The same relation holds for the loaded words after independent
binding histories with common library snapshots and model biases.
Every other byte, including alignment padding, must agree literally.
RELA may overwrite different file bytes.

Run the [replay](../verification/link_dynamic_publication.py) from the
repository root with both toolchains and a built Bald linker.

```sh
export LEAN_PATH=$(mktemp -d)
(cd verification && python3 ../scripts/compile-lean.py --deps \
    --exe LinkReferenceDynamicMain LinkReferenceDynamicPublicationProofs)
python3 verification/link_dynamic_publication.py "$LEAN_PATH/LinkReferenceDynamicMain" --bald target/debug/bald-elf
```

The replay builds 96 GNU and LLD links with 640 input records. It
varies provider order, retention, extraction reports, grouped thin and
regular archives, placement and symbol declaration order. It checks
both images through glibc and requires a standalone Lean link of the
extracted objects to match the fresh reference bytes. In 48 commands
the data addresses differ and in 16 the symbol slots differ. Twelve
Lean images also satisfy the original ordered command check directly.
The matrix rejects 4,096 edits to records, symbols, version groups and
literal bytes. It then runs the 96 native commands below unchanged, including
references discarded by GC. Both image modes of
`scripts/check-relr-proof.sh` run this comparison.

For existing links, use the same `argv` and `files` JSON array as
`dyn_proof.py --commands`. Keep the inputs and Bald outputs next to
the manifest. The checker constructs the reference images in memory.

```sh
python3 verification/link_dynamic_publication.py --commands path/to/commands.json
```

The joint check uses the native command grammar above. It needs one
public data export to locate the payload, unique dynamic symbol names,
a physical version table and at least one live relocation. It covers
direct versioned imports and local relative pointers in writable data.

## Checking a graph of code and data publications

The [graph checker](../verification/LinkReferenceDynamicCaptureGraph.lean)
starts with two empty library inventories. Give it a JSON array of Bald
commands, providers first. Each command supplies `argv` without the
program name and `files` with the names of its objects, archives, external
thin members and version script. The output and all the snapshots are
files in the manifest directory. Earlier shared object outputs are
available automatically. An optional `reference` filename requests an
exact comparison with a standalone Lean link.

```json
[
  {
    "argv": ["--flavor", "ld.bfd", "--eh-frame-hdr", "-o", "libanswer.so",
             "--gc-sections", "--as-needed", "--hash-style=both",
             "-z", "lazy", "-z", "relro", "-rpath", "$ORIGIN",
             "-shared", "-soname", "libanswer.so", "answer.o"],
    "files": ["answer.o"]
  },
  {
    "argv": ["--flavor", "ld.bfd", "--eh-frame-hdr", "-o", "app",
             "--gc-sections", "--as-needed", "--hash-style=both",
             "-z", "lazy", "-z", "relro", "-rpath", "$ORIGIN",
             "-pie", "--dynamic-linker", "/lib64/ld-linux-x86-64.so.2",
             "start.o", "libanswer.so", "-rpath-link", "."],
    "files": ["start.o"]
  }
]
```

The [driver](../verification/LinkReferenceDynamicCapture.lean) accepts
this order with either flavor, either GC and retention policy, all three
hash styles, eager or lazy binding and either RELRO setting. An optional
`-z pack-relative-relocs` precedes `-rpath`. A shared object can specify
`--version-script=FILE` after the SONAME. Give regular objects first,
then archives or groups, then earlier shared objects. Preserve the flat
filenames and the bytes from link time. The check assumes faithful
capture. Every output name is fresh and each shared object is checked
before use. Cyclic builds and libraries supplied outside this graph are
outside this interface.

Both inventories must select the same input bytes, imports, retention
decisions and ordered DT_NEEDED names. With LLD, references at the same
arrival time usually use file order. A versioned member name disables
Bald's one-pass selection, so the replay uses extraction order in that
case. The [retention proof](../verification/LinkReferenceDynamicProgramRetention.lean)
computes occurrence use bits from the ordered selection rules, including
demand from earlier libraries. The translated Rust loop must give the
names in both output directories.

The [proofs](../verification/LinkReferenceDynamicCaptureProofs.lean)
connect every [jointly checked use](link-dynamic.md#joint-publication-of-code-and-data)
and every physical site in either output to an original archive or
root occurrence. They recover the extraction trace, input ordinal, group
rank, section and SHT_RELA entry. With GC the section is reachable.
Replaying the [individual row](../verification/LinkReferenceDynamicCaptureRows.lean)
at its packed address must yield that same use. One GOT word may serve
many uses. Each use still has a corresponding site and binding result
in both images. The checker covers ordinary x86-64 links subject to the
placement and instruction limits of `--compare-publication`.

```sh
export LEAN_PATH=$(mktemp -d)
(cd verification && python3 ../scripts/compile-lean.py --deps \
    --exe LinkReferenceDynamicMain --exe LinkReferenceDynamicCaptureReplay \
    LinkReferenceDynamicCaptureProofs)
export BALD_LEAN_BIN="$LEAN_PATH"
python3 verification/link_dynamic_publication_graph.py "$LEAN_PATH/LinkReferenceDynamicMain" --bald target/debug/bald-elf
python3 verification/link_dynamic_publication_graph.py --commands path/to/commands.json
```

The first replay checks 16 graphs, 80 publications and 296 input uses.
It cycles through all twelve combinations of hash style, RELRO and
relative relocation packing. Add `--all-layouts` to check each combination
on every graph, for 192 graphs, 960 publications and 3,552 input uses.
Both modes run the images with glibc, including a PIE with two direct
libraries sharing a versioned provider. A discarded call selects an
additional library only under GNU retention. A regular member extracts
a versioned member from an earlier thin archive. The negative controls
change the command, provider inventory, map, external member, addend,
instruction, standalone output and retention MIR.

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
