# Incremental ELF symbol version tables

A warm link can import the same symbol at version index 5 that a fresh
link calls index 3. The meaningful comparison follows each index through
the version records to the provider and version name. A provider's
definition at index 2 has special lookup behavior, so the comparison
retains that distinction on definitions.

## Update theorem

[The Lean algorithm](../verification/DynIncremental.lean) models the
LLD-mode import policy in
[Requirements](../crates/bald-elf-replace-dynsym/src/imports.rs) and
[rewrite](../crates/bald-elf-replace-dynsym/src/lib.rs).
Each request supplies the chosen library, version and weak binding.
Adding a version uses the next index above the old maximum, beginning
at 2. Repeated references reuse that index. Filtering drops obsolete
requirements after allocation. A version is mandatory if at least one
current reference to it is strong.

* `update_exact` proves that the resulting table has precisely the live
  keys, with unique indices and stable numbers for survivors.
* `index_exact` proves that every fast-path index fits the 15-bit field
  and resolves to the intended pair.
* `strength` proves the mandatory-index test equivalent to a strong
  reference to the same version in the same library.
* `history_exact` proves pointwise agreement with construction from
  scratch for arbitrary finite lists of revisions and any valid initial
  table. The logical fresh model uses natural numbers. The theorem is
  about the observations of successful publications, without a claim
  that any revision fits the available file or index space. The caller
  supplies eligibility to reuse. Definition changes take the fresh path.

[Physical replay](../verification/DynIncrementalPhysical.lean) reads both
outputs with the dynamic ELF reader. It compares normalized dynamic
symbol rows, version contracts including parents, hidden bits, provider
names and weak flags. It checks the *actual* warm indices and mandatory
index set against the predicted update. `replay_exact` proves that
every accepted pair matches under these observations, including when
the next edit starts from a sparse table. Addresses and raw row order
are outside the comparison. The parser supplies the version assigned to
each symbol. The replay derives demands from the fresh image's indexed
imports and covers links without extra unsourced requirements.

## Loaded observations

[DynLoaded.lean](../verification/DynLoaded.lean) compares the actual
modeled words with a computation from the resolved plan. The observation
for each relocation includes its offset from a supplied slot base, its
symbol name, requested version and value relative to a supplied provider
base, modulo 2⁶⁴. `Program.trace_sound` proves the two lists agree for
any reachable object. `versioned_rebind` proves equality between two
such observed lists exactly when their predicted lists agree. The two
programs can have different versions, slot addresses, lookup modes,
provider addresses and load biases. This equivalence needs a separate
check that the two plans do agree. Equality of the version requirements
alone does not imply the same selected addresses.

Each of the nine import revisions runs in two fresh processes, one with
the warm image and one with the cold image. The native probe obtains
the link map, addresses the assembly's slot array by name and compares
every pointer with its actual target symbol and payload. Lean checks
the 34 live pointers from the 18 loads against the complete modeled
relocation traces, including the version names, and compares the
normalized warm and cold observations at every revision.

## Fresh Lean shared objects

[The differential driver](../verification/link_dynamic_history.py) runs two
histories against the [Lean shared-object linker](link-dynamic.md). Each
revision gets a new Lean image. Each glibc load uses a new process.
Both linkers request eager binding. The Bald output, cache and placement
records persist across edits. At each step [`LinkReferenceCompare`](system-link.md#comparing-other-linkers) locates the
exported data in both images and compares its bytes after applying
relocations.

* Six export revisions include a null hit and four patches to initialized
  data and code, ending with a reversion. The loader checks the returned
  value, data alignment, initial value and a write through the export.
  [Exports.shared](../verification/DynIncrementalExports.lean) relates
  every compared row to a public symbol, its size in the mapped dynamic
  symbol table and every loaded byte of its body. This comparison permits
  different addresses and row orders. It covers nonempty file-backed
  exports in images without dependencies or relocations.
* Eleven import revisions exercise seven replacements, two null hits and
  two full links. They add, remove, reorder and restore versioned imports
  from a shared provider. Both linkers get the same object and provider.
  The object includes a function with unwind data that returns the number
  of pointer slots. A second load on each side checks this function after
  every edit. The replay checks the version update from the previous warm
  image and compares all live pointer observations. At least one revision
  must differ in raw version indices.

Controls change code, data, symbol size, a hash chain, a version hash
and a version index. A self-consistent older publication is also checked
against the reverted input. The controls run only through the offline checker.

## Calls from an incremental PIE

[The PIE history](../verification/link_plt_history.py) links a versioned
math library with Lean. It edits the caller's immediate operand, redirects
calls, drops and restores imports, then changes the library in place with
the caller untouched. Bald and Lean link the same caller with an unwind
record for `_start`. Seventeen revisions include two null hits, three
patches and four replacements. The remaining eight use full links.

At each step [`LinkReferenceCompare`](system-link.md#comparing-other-linkers) checks the instructions and the binding for
every call against a fresh Lean PIE. Before each replacement the previous
executable must fail this check even though the edit changed only
relocation targets. The two producers may choose different addresses.

Two steps switch between `-z lazy` and `-z now` with unchanged inputs.
The test reads both eager-binding flags in each image. Each pair runs
under glibc with the default environment, `LD_BIND_NOW` and `LD_BIND_NOT`.
For the original call sequence it counts glibc's bindings, including
the unreachable call after exit. Only eager resolution binds this slot.
Lazy lookup with `LD_BIND_NOT` must resolve the repeated call twice.

## Reproducing both dynamic comparisons

Run on x86-64 Linux with the pinned Lean toolchain and executable tmpfs.

```sh
cargo build --locked -p bald-elf --no-default-features
export LEAN_PATH=$(mktemp -d)
(cd verification && python3 ../scripts/compile-lean.py --deps \
  DynLoaded DynIncrementalExports DynIncrementalBare --exe LinkReferenceLinker --exe LinkReferenceCompare)
TMPDIR=/dev/shm python3 verification/link_dynamic_history.py \
  "$LEAN_PATH/LinkReferenceLinker" --linker target/debug/bald-elf
TMPDIR=/dev/shm python3 verification/link_plt_history.py \
  "$LEAN_PATH/LinkReferenceLinker" --linker target/debug/bald-elf
```

## Standalone requirements

A loader feature such as GLIBC_ABI_DT_RELR can have a version
requirement with no corresponding dynamic symbol. [The standalone
requirement proof](../verification/DynIncrementalBare.lean) starts
after allocating new indices. It classifies requirements using all old
symbol indices plus the new imports, before removing retired imports.
This distinguishes an old version that just lost its last use from
one that the linker required independently.

`keep_exact` proves that pruning retains precisely the live and
standalone records. `weaken_exact` shows that only symbol-backed
versions take their strength from the new references. `preserve` and
`persistent` keep the exact index, names and mandatory bit for a
standalone requirement over one pass or arbitrarily many passes that
continue to see no reference to it. `fresh_exact` compares the result
with a fresh construction carrying the standalone demands. These
theorems assume the supplied symbol-index sets. The physical paired
DSO histories above exercise symbol-backed versions.

## Version indices and flags in Aeneas

[DynImports.lean](../verification/DynImports.lean) connects the
[index and flag rules](../verification/DynImportsMir.lean) to the table
model. `read_next` proves that scanning the raw indices, including
hidden bits, computes the next index of the normalized table.
`exhausted` characterizes when a new key exceeds the incremental limit.
The incremental allocator requires its **next** cursor to stay strictly
below 32768. `reserve_fast` proves that every projected allocation fits
on an accepted fast path and pruning yields the published table.
`retain` and `weaken` connect membership and the 16-bit flag operations
to the standalone requirement specification. [The incremental encoder](dyn-writer.md)
then agrees with the full writer on the same ordered records.

[Imports.lean](../verification/aeneas/control/Imports.lean) checks the
typed operands of the production methods and their closures. Lean verifies
the masks, checked increments, strict limit and flag operations against
these rules. It also checks the event sequence for all 32 combinations of
lookup, allocation, name and provider outcomes. Reversing any of the five
switches must change at least one sequence.

These checks assume successful parsing, the selected library and version
key, and the contracts of collections and iterators. They establish the
specified observations of the extracted graph. The
[encoder proof](dyn-writer.md#replacement-encoder) additionally follows
the functional translation of both loops.

## Production evidence

Run `python3 verification/dyn_incremental.py --linker target/debug/bald-elf`
with the Lean modules on `LEAN_PATH` and the pinned Rust tools.
[The native histories](../verification/dyn_incremental.py) require the
actual route from Bald's statistics. Every warm output has a separate
uncached fresh link. Twelve revisions cover two initial links, seven
replacements, one patch and two full fallbacks.

* A weak-only requirement becomes mandatory when a second symbol uses
  the same version, then weak again when that symbol disappears. V2
  leaves a hole, V3 takes index 4, then V2 returns at index 5.
  Losing the original strong import triggers a full link.
* A provider exports a nondefault V1 and a default V2 alias. Editing
  data patches in place. Replacing V2 by V3 in the version script
  triggers a full link.

[The Rust probe](../verification/dyn_incremental_probe.rs) includes the
production import module unchanged. It reopens each previous image and
runs `read`, `entries`, `had`, `keep`, `weaken` and `encode` on the
fixture's symbol demands. It compares every byte of the resulting
dynamic string and requirement tables, plus DT_VERNEEDNUM, against the
published replacement. Three temporary edits in copies of the production
module each failed the encoded-byte comparison. They reused index 2,
kept retired requirements or cleared the weak-only flag. Six file
corruptions separately exercise the Lean comparison, including an index
pointing at a different live version and a changed hidden bit.

The same probe exercises 512 synthetic inputs to the production
`had`, `keep`, `weaken` and `encode` methods. Three sparse indices in
two libraries include a high bit and a name used by both libraries.
Each index independently starts weak or strong and is standalone,
retired, live with weak references only or live with a strong reference.
Lean compares the resulting library count, record order, indices,
flags and decision to rewrite the table.

These executions check the Rust path for these fixtures. They do not
establish universal Rust refinement, prove the planner's eligibility
decisions or derive a fresh link's requirements from source objects.
