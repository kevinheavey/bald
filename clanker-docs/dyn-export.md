# GNU hash export order and copy-alias indices

`Relr.Dynamic.Export.plannedProducer` in
[`DynExportIndex.lean`](../verification/DynExportIndex.lean) takes classified
dynamic symbols in arbitrary order within each class. It proves that GNU
hash construction succeeds and, for **every** byte-string query and index,
lookup returns that index exactly when a numbered global or copy alias
has that spelling at that position. Equal names at different indices
remain distinct. This result discharges the sorted-bucket premise of
`Relr.Dynamic.Index.producer` for the computed order.

## From classified rows to lookup

1. `Inputs` models the classes in
   [dynsym.rs](../crates/bald-layout-dyn-info/src/dynsym.rs). Undefined
   imports, participating symbols and policy-marked undefined TLS exports
   form the unhashed prefix after symbol zero. Canonical imports, copies
   and the remaining exports form the global tail. Copy aliases follow.
   `plan` proves the independently calculated defined count, first hashed
   index, hashed count and their sum match these lists.
2. [DynExport.lean](../verification/DynExport.lean) models the group and
   run prefix sums in
   [bucket_order](../crates/bald-layout-dyn-gnu-order/src/lib.rs). The
   destination in `parallel` counts all smaller keys, then equal keys in
   earlier runs, then earlier equal keys in this run. `scatter` identifies
   the row written at that exact slot. The generic row type can include
   its original position, as in the Rust position array. `chunked` proves
   that stable counting by group and then by low bits gives one stable
   counting sort, for any positive group width and any run partition.
   This includes width one and a partially occupied final group.
   `permutation`, `sorted`, `stable` and `fastPath` establish multiplicity,
   bucket order, tie order and agreement with skipping sorted input.
3. `covers` connects the 32-bit hash shape used for sorting to the
   64-bit table writer. `indices` proves gapless, unique absolute indices
   and row preservation. `divided` and `assigned` characterize the packed
   global and alias vectors after splitting the numbered sequence.
   `occurrence` locates each input occurrence and its string offset,
   hash and version at the corresponding position, including bucket
   collisions. `prefixKept` preserves the unhashed names.

## Production checks

Run the following from the checkout with Lean's module path set to the
verification build directory, after building `DynDirectory`, `DynIndex`,
`DynExport` and `DynExportIndex` in dependency order.

```sh
python3 verification/dyn_export.py --linker target/debug/bald-elf
```

* The [Rust probe](../verification/dyn_export_probe.rs) calls the real
  ordering library against a separate stable sort using one and four
  Rayon threads. Its 312 calls exercise dense and sparse maps, cached
  and recomputed hashes, mixed and all-alias tails, repeated non-UTF-8
  names, transitions at 256 buckets and 16,384-row runs, and sizes up
  to 32,771. It checks both hash fields, version entries, names, global
  indices, alias payloads and absolute indices. [Lean replay](../verification/DynExportReplay.lean)
  compares the version-tagged permutation on 27 of the smaller traces.
* Twelve pairs of x86-64 executable links exercise copy aliases with
  both linker flavors. The SysV-only image supplies the original
  export and alias sequences. Replay puts the sole copy before ordinary
  exports to account for lld's SysV-only file ranking. It checks every
  dynamic name in order against the dual-hash image, shared copy addresses
  and section indices, and the complete GNU hash bytes. It rejects
  exchanged name references and flipped bucket bits in each pair.

The proof starts after selection and classification. It relies on correct
class tags, input names and cached hashes, consistency of the parallel
input arrays, valid unique global IDs for map writes, and representability
in the Rust index types. It establishes the counting algorithm and lookup
contract. The correspondence to Rust array operations, unsafe writes and
Rayon scheduling is tested, with no machine-checked translation of those
operations here. Name lookup produces candidates for later version and
binding resolution.
