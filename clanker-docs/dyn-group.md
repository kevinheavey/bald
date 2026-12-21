# Milestone 4 — Versioned ELF binding and publication

A new library can supply every address that a program uses and still
be an incompatible upgrade. Suppose the root requires V1 from
`left.so`. If that library drops V1 but still defines V2, a matching
version in `right.so` cannot repair the requirement. Once the named
requirements pass, an earlier object can still interpose on a reference.

The [group checker](../verification/DynGroup.lean) establishes which
objects satisfy the requirements and which definitions supply the addresses.
The [assignment](dyn-layout.md), [writer](dyn-writer.md) and
[incremental update](dyn-incremental.md) proofs cover construction and
publication of the version tables that a loader consumes.

[Dynamic runtime coverage](dyn-runtime.md) tracks lazy binding, TLS,
IFUNC, COPY, lifecycle callbacks, mixed execution and the 21-target ABI
matrix. The [mixed graph certificate](dyn-runtime-graph.md) combines
versioned provider lookup and runtime effects in one virtual memory.

## Running the checks

On glibc Linux x86-64 with Lean 4.36.0, the pinned Rust toolchain, GNU
binutils, multi-target Clang, llvm-mc and Python 3, run the focused suite from the repository root.

```sh
scripts/check-relr-proof.sh --dynamic
```

The command compiles the proofs with warnings as errors and checks
the transitive dependencies of the audited theorems against the three
standard Lean axioms in [DynCheck.lean](../verification/DynCheck.lean).
It regenerates the Rust MIR projections, checks mutations, runs the Rust
probes and tests the actual linker. The ordinary proof command includes
the Lean and MIR checks. Use `--images` for the wider integration suite.

## What a successful load establishes

Start with [Search.certify](../verification/DynSearchVerify.lean) for
a root path and a captured namespace. Each inventory entry supplies
bytes, load bias, physical identity and path spellings. For files already
identified by SONAME, `Relr.Dynamic.verify` takes the root and a list of
libraries in any order. Only reachable objects contribute to lookup.
Both entry points default to strict version checking and ordinary weak
binding. The two policies can be changed independently.

| Question | Evidence |
| --- | --- |
| Which files load? | [Path search](dyn-search.md) proves first-hit selection, reuse and isolation across namespaces. `Search.verify_sound` connects each DT_NEEDED ordinal to the actual canonical provider chosen for it. [Discovery](dyn-dependencies.md) gives breadth-first order with cycles and shared dependencies. |
| Which records exist? | [The version reader](dyn-version.md) checks the linked headers and auxiliaries in both directions, including gaps, parents, flags and hidden bits. [The hash reader](dyn-hash.md) derives the count independently from SHT_DYNSYM, the SysV chain count or a packed sectionless GNU lookup layout and checks both hash tables against the searchable rows. |
| Is the upgrade compatible? | [version_contract](../verification/DynContract.lean) follows a mandatory physical Vernaux to a same-name Verdef in the specified dependency, even for a requirement without a live symbol. A weak requirement can lack a matching version. `version_compat` admits glibc's exception for a provider with no DT_VERDEF. |
| Who supplies a value? | [Resolution](dyn-resolve.md) follows the active hash chain, symbolic binding, visibility, version and weak rules. `winner_indexed_with` ties the selected row to every present hash table at the same symbol index. Both ordinary binding and LD_DYNAMIC_WEAK feed the combined relocation proof. |
| What changes in memory? | `program_sound` gives `Linked.result` for every reachable object. In any permutation of its decoded writes, each site is visited once and contains the specified 64-bit value. Bytes outside those intervals retain their mapped values. [Application](../verification/DynApply.lean) preserves distinct requests for different versions of one name. |

## Construction and updates

[LayoutWriter.imported](../verification/DynLayoutWriter.lean) connects
first-use allocation to the exact Versym word read back at an arbitrary
symbol ordinal. The fresh writer covers Verdef and Verneed chains as well.
[Encode.equivalent](../verification/DynEncode.lean) compares the
incremental encoder with the fresh writer on the same ordered records.

[Incremental.history_exact](../verification/DynIncremental.lean) proves
agreement with fresh construction after each modeled publication.
[Physical replay](../verification/DynIncrementalPhysical.lean) compares
warm and cold files by symbol, provider, version, alias and strength.
It checks the actual surviving indices through edits, even when the
cold link numbers the same names differently. Standalone requirements
retain their original flags across pruning.

## What was tested independently

* [Main replay](dyn-native.md) covers 12 loads, 120 live words and 15
  refusals. Both relocation schedules are checked against glibc.
* [Search](dyn-search.md) covers eight dlmopen cases. [Interposition](dyn-resolve.md)
  compares 16 cases against native pointers. [Version replay](dyn-version.md)
  checks Bald's two modes and GNU ld.bfd.
* [Hash replay](dyn-hash.md) covers 18 accepted files and four truncated
  chains with and without sections, including 32 colliding names and
  extended section numbering.
* [Rust probes](dyn-writer.md) cover 4,096 assignment histories, six
  complete buffers and 16 short reservations. [Incremental tests](dyn-incremental.md)
  cover 12 revisions, 18 warm and cold loads with 34 live pointers, seven
  direct probes, 512 standalone requirement cases and six corrupted outputs.

## Proof boundary

The ordinary group theorem uses a fresh namespace, stable filesystem
snapshot, supplied load biases and distinct canonical identities. It
supports five little-endian ELF64 machines, an executable or shared
root and ET_DYN dependencies. Memory is modeled separately per object.
[The ELF reader](../verification/DynObject.lean) checks file-backed
writable sites, metadata separation and variable-length lookup reads
without writable loads. It handles RELR, RELATIVE, absolute, GLOB_DAT
and JUMP_SLOT words. A sectionless file needs a SysV hash count or
the packed GNU-only layout described in [dynamic hash lookup](dyn-hash.md).

The additional [runtime proofs](dyn-runtime.md) have their own admission
checks and limitations. Separate proofs cover [x86-64 execution](dyn-machine.md),
[Linux segment mapping](dyn-kernel.md) and [glibc binding instructions](dyn-glibc.md). The production proofs trust the MIR
translation, compiler and library contracts. Provider and script selection,
planner eligibility and the derivation of relocation demands from input
objects remain upstream assumptions. The history theorem concerns version
metadata. It makes no claim of identical process addresses or byte-for-byte
identical warm and cold executables.
