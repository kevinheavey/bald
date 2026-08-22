# Correctness discovery backlog

This file records batched correctness discoveries before implementation. The
goal is to separate discovery from repair: run a broad differential campaign,
group related mismatches, then fix a coherent batch behind one full gate.

## 2026-08-22 ELF shared-object audit

Baseline: `45bd7b3`. Run:

```sh
cargo build --release -p bald
scripts/audit-dso-compat.py --keep --all
```

The audit builds a runnable, versioned DSO with a real `DT_NEEDED` edge and a
non-PIE consumer. It applies 46 deterministic mutations across the ELF header,
section table, dynsym/dynstr, dynamic tags, symbol visibility/binding and GNU
version tables. Each image is linked by GNU ld.bfd, ld.lld and Bald, executed
through the system loader, and compared on `DT_NEEDED` plus relevant dynamic
symbols.

The first three-way run found 29 observable disagreements:

- 15 cases where GNU and LLD agree and Bald differs;
- 9 three-way/reference-split cases;
- 2 GNU-only differences where LLD and Bald agree;
- 3 LLD-only differences where GNU and Bald agree.

The raw report is `/tmp/bald-dso-systematic-audit-round357-v3.txt`; retained
fixtures are named at the end of that report. “Consensus” below means both
reference linkers agree, not merely that one tool is stricter.

### Round 357 batch result

ELF-001 and ELF-002 are resolved. The exact shipping-PGO candidate now matches
GNU and LLD for both the valid versioned-COPY baseline and the no-SONAME path
case, including runtime, `DT_NEEDED`, dynsym and versym metadata. The complete
audit fell from 29 to 27 three-way mismatches without changing any malformed
case into a crash, timeout or loader-only failure.

Two ordinary integration regressions independently preserve the discoveries:
one executes ordinary and explicit requests for a versioned COPY relocation
and requires one `feature_data@PROBE_1` definition plus its provider verneed;
the other executes no-SONAME DSOs while requiring exact `./libnaked.so` and
absolute-path dependencies, plus `libnaked.so` (not the resolved `-L` path)
for `-lnaked`. The final report is
`/tmp/bald-dso-output-identity-round357-final-audit.txt`.

### Round 358 batch result

ELF-003 through ELF-005 are resolved as one table-contract batch. A shared
ELF64 invariant rejects non-64-byte section-header records before either the
DSO parser, regular-object parser or bytewise archive-member summary assumes a
fixed `Shdr` layout. The DSO reader now also requires 24-byte dynsym entries,
an in-range `sh_info`, and an `SHT_STRTAB` dynsym link. Dynsym, `DT_SONAME` and
`DT_NEEDED` offsets are checked rather than mapping an out-of-table value to an
empty name.

The exact shipping-PGO audit moves from 27 to 20 three-way mismatches. All
seven targeted consensus cases now reject at link time like GNU and LLD:
`shentsize-zero`, `shentsize-65`, both invalid dynsym entry sizes,
`dynsym-info-oob`, `dynstr-wrong-type` and `soname-oob`. Existing malformed
dynsym-name and `DT_NEEDED` offset cases remain clean link-time rejections. No
reference-split case was made stricter: `dynsym-info-zero`, size remainders,
version-table lenience and the `.dynamic` link behavior remain deferred.

One deterministic integration matrix preserves the complete contract with a
valid control DSO, nine independently mutated DSOs, both malformed ordinary
object headers, and a malformed object reached through the archive summary
path. The common object check is deliberately outside the two profile-hot
parser control-flow graphs: the first direct placement invalidated their
committed PGO hashes, and the performance gate caught it before publication.
The final exact-PGO build keeps those profiles applicable. The audit report is
`/tmp/bald-elf-table-contracts-round358-final-audit.txt`.

### Round 359 batch result

ELF-006 is resolved. A GNU versym section now declares exact two-byte entries,
and every covered defined dynsym with an index above `VER_NDX_GLOBAL` must
resolve to a parsed verdef name. This rejects both unknown indices and a
missing verdef graph instead of silently publishing those definitions as
unversioned. Every non-terminal `vd_next` edge must also land on another
complete verdef record inside the same section.

The exact shipping-PGO audit moves from 20 to 15 three-way mismatches. Both
invalid versym entry sizes, `verify-versym-unknown`, `verdef-missing` and
`verdef-next-oob` now reject at link time like GNU and LLD. The parser remains
deliberately tolerant of a short versym table, a missing versym section, an
unused out-of-section base aux record, and odd versym/verdef string links where
the reference linkers split. The remaining 15 audit rows are the recorded
reference-policy splits plus the intentionally deferred malformed `.dynamic`
link lenience difference; none is an untracked ELF-001 through ELF-006 item.

A deterministic integration matrix preserves the five consensus rejections
beside a valid versioned control link. The final report is
`/tmp/bald-version-graph-round359-final-audit.txt`.

## Confirmed fix backlog

| ID | Priority | Finding | Consensus evidence | Likely batch |
|---|---:|---|---|---|
| ELF-001 | P1 | A COPY relocation against `feature_data@@PROBE_1` is emitted by GNU and LLD as one defined `feature_data@PROBE_1`. Bald emits that definition plus an extra unversioned `feature_data`, and assigns the copy `VER_NDX_GLOBAL`. This publishes an ABI-visible name neither reference exposes and can change version lookup/interposition. | Valid unmodified `baseline`; both references produce identical dynsym/versym metadata and run. | DSO output identity |
| ELF-002 | P1 | Without `DT_SONAME`, the dependency identity must be the input token. GNU and LLD preserve `/absolute/libprobe.so` and `./libprobe.so`; Bald reduces both to `libprobe.so`. The emitted executable can load a different library or fail outside the original search environment. | Valid `soname-removed`; both references preserve the exact absolute and relative input spellings. | DSO output identity |
| ELF-003 | P2 | ELF section-table entry size is ignored. Bald accepts `e_shentsize=0` or 65 and reads fixed 64-byte records; both references reject. The same omission is confirmed on a regular relocatable object, not only a DSO. | `shentsize-zero`, `shentsize-65`, plus `/tmp/bald-object-header-audit.0czIFc`. | ELF table contracts |
| ELF-004 | P2 | DSO dynsym contracts are not validated: `sh_entsize` may be 0/32, `sh_info` may exceed the symbol count, and the linked dynstr may have a non-`SHT_STRTAB` type. Bald completes the link while both references reject the image. | `dynsym-entsize-zero`, `dynsym-entsize-32`, `dynsym-info-oob`, `dynstr-wrong-type`. | ELF table contracts |
| ELF-005 | P2 | Dynamic string offsets are lossy. `c_str` maps an out-of-range `DT_SONAME` to an empty string, so Bald emits an empty dependency and fails only in the loader; GNU and LLD reject the input at link time. The same helper can silently erase malformed symbol and `DT_NEEDED` names. | `soname-oob`; both references reject, Bald links then fails at runtime. | ELF table contracts |
| ELF-006 | P2 | GNU version metadata is accepted without a complete graph: versym entry size is unchecked, unknown versym indices become unversioned, a missing verdef table is tolerated, and an out-of-section `vd_next` silently terminates parsing. This can turn a corrupt versioned definition into an ordinary binding. | `versym-entsize-zero`, `versym-entsize-four`, `verify-versym-unknown`, `verdef-missing`, `verdef-next-oob`; both references reject each relevant shape. | Version graph validation |

## Reference splits and intentional deferrals

These remain recorded but are not fix commitments:

- A section-name-less DSO is accepted by LLD and Bald but rejected by GNU.
  ELF permits `SHN_UNDEF` when section names are absent, so accepting it is not
  a Bald defect.
- `EI_VERSION=0`, an empty SONAME, short versym data, several section-size
  remainders, and some verdef aux/link corruptions produce GNU/LLD disagreement.
  Prefer a clear error where it prevents a broken output, but do not claim
  reference consensus.
- GNU and LLD ignore a corrupt `.dynamic` `sh_link` and recover strings through
  dynamic tags; Bald follows the section link and rejects the dependency.
  The input violates the section contract, so compatibility lenience is low
  priority.
- LLD timed out on the deliberately overlapping `verdef-next-one` chain while
  GNU and Bald rejected it. That is not a Bald issue.
- All three linkers reject the synthetic section-header-less DSO as a link
  input even though the runtime image remains loadable. This is a shared
  feature gap, not a differential regression.

## Planned fix batches

1. **DSO output identity (complete, round 357):** ELF-001 and ELF-002 were fixed
   together with valid runtime and metadata regressions for versioned COPY
   symbols and exact no-SONAME path spelling.
2. **ELF table contracts (complete, round 358):** ELF-003 through ELF-005 were
   fixed with shared object/archive entry-size validation, DSO dynsym shape and
   link validation, and checked dynsym/dynamic string offsets. One mutation
   matrix preserves every consensus rejection.
3. **Version graph validation (complete, round 359):** ELF-006 was fixed with
   exact versym entries, defined-symbol index existence and bounded verdef
   graph edges, while retaining every recorded reference-split tolerance.
4. Re-run the full 46-case audit after each batch. A fix must reduce the
   consensus-discrepancy count without converting rejection into a crash,
   timeout or loader-only failure.

## Next discovery campaigns

- Build a valid DSO product matrix over unversioned/default/non-default
  symbols; FUNC/OBJECT/TLS/IFUNC; strong/weak/protected definitions; PIE,
  non-PIE and shared consumers; SONAME/path forms; and positional
  `--as-needed`. Compare runtime plus normalized dynsym/version metadata.
- Add the same deterministic mutation approach for relocatable ELF inputs:
  section/symbol/string contracts, extended indices, relocation link/info and
  entry sizes, COMDAT groups, compressed sections and merge strings.
- Add an archive extraction matrix covering GNU/BSD names, 32/64-bit symbol
  indices, thin members, duplicate definitions, cycles and malformed indexes.
- Port high-value valid cases to AArch64 and RISC-V after x86-64 triage. Parser
  invariants are shared; architecture-specific relocation and flag products are
  not.
- Keep crash fuzzing, semantic generation and deterministic mutation as three
  distinct layers. A clean crash fuzzer is not evidence of GNU-compatible
  acceptance or output metadata.
