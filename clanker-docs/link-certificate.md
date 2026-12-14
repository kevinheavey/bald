# What an incremental ELF link can certify

Suppose a caller still refers to a weak function. The function grows,
another object adds a strong definition, and the caller never changes.
A matching timestamp on the caller says nothing about where its call
and its saved function pointer should go.

[LinkObjects.from_commands](../verification/LinkInvocation.lean) checks
a finite history of static x86-64 ELF outputs against the **captured
command and its input files**. Each success needs one executable.
The checker reconstructs the source contributions, determines the winner
for each reference, recovers the placement, then derives the bytes of
a fresh link at that placement. For direct links, every live relocation
and ordinary byte in the reconstructed contributions must agree.
For a retained function entry, the checker additionally follows the jump
from that entry to the selected body. It can also check
rejected revisions by proving that the input violates the strict resolution
rules. [rejection_preserves](../verification/LinkInvocation.lean) ties both
complete snapshots to the last published executable, even across consecutive
failures. Replay starts with no previous file, so a rejection cannot be
the first event in the command manifest.

The theorem quantifies over all histories accepted by this offline
checker. An [opt-in driver](link-driver.md) also checks each candidate
before publication. It retries with a fresh link if the incremental
attempt fails or produces an invalid candidate. If neither passes, the
previous public file remains intact. The default Rust command runs
without this gate.

## What the proof connects

| Stage | Result |
| --- | --- |
| [Command](../verification/LinkConfig.lean) | Require the entire recorded argument list to round-trip. Derive input order and GC. Read the optional absolute assignment from a decimal flag or the exact script bytes. |
| [Archive](../verification/LinkAr.lean) | Walk physical GNU archive headers. Match every index name and member offset against the embedded objects in order. For any remaining pool of members the first index hit agrees with a scan of their definitions. |
| [ELF inputs](../verification/LinkObjects.lean) | Read ET_REL section data, names, symbols, COMDAT groups and RELA records. Keep a literal for every ordinary byte outside a relocation. Assign section identities by file and section index. |
| [Resolution](link-resolve.md) | Follow ordered archive demand, discard losing groups, select the first surviving strong definition or the first weak one, then compute reachability from the entry when GC is enabled. A separate positional specification gives the winner. |
| [Binding reuse](../verification/LinkPlan.lean) | Validate cached rows against their ordered candidates and independent winner rule. No cache integrity premise is needed. A row can never supply a placed address. The old cache and an arbitrary extra list can contain stale, missing, extra or contradictory results. |
| [Layout and repair](link-layout.md) | Compute current virtual places, file offsets, addresses and encodings. Check fit, field separation and coverage. A previously valid physical field can stay only if its required encoding is unchanged. |
| [Revision policy](../verification/LinkHistory.lean) | Try repair or force a full build. If repair declines, try a fresh layout. Refusal preserves the entire modeled state. For all finite revisions, each success agrees with every successful fresh construction of the same source. This theorem covers the executable Lean algorithm. |
| [Actual files](../verification/LinkAudit.lean) | Recover each live section through its surviving labels, check binding, symbol size, entry, PT_LOAD coverage and permissions, and compare every reconstructed field with the physical file. |
| [Forwarding](../verification/LinkForward.lean) | Infer one public entry from an ABS64 reference. Check its executable mapping, the jump and every redirected use. Every other field must still agree byte for byte with the direct reconstruction. |
| [Unwind ranges](link-unwind.md) | Match live section ranges to physical frame records and the search index. For every program counter, lookup returns exactly the live range containing it. |
| [History certificate](../verification/LinkCertificate.lean) | For direct and forwarded images, the body layout provides a feasible fallback. The Lean policy succeeds with the same observations for any old image, cache, proposed placement and reuse flag. The omission theorems characterize exactly which physical fields a whole-field writer may skip, including the jump. |

At a **fixed placement** with the same entry strategy, equality means
per-field byte equality.
For **different placements**, compare in input site order after adding
back the place for a relative field and subtracting the current resolved
target modulo 2⁶⁴. This preserves addends and literal bytes. The checker
also validates the target before normalization.
[Correct.targets](../verification/LinkResolveTargets.lean) recovers the
actual destination of a direct call with addend −4 and the value of an
absolute 64-bit function pointer with zero addend from the output bytes.
Both must address the winner selected by the source rules. This catches
a stale pointer even if the caller, pointer and target all moved.

## Evidence from Rust

* [Cache admission](link-cache.md) has six Kani harnesses using extracted
  production Rust bodies. They check the fast-link gates, input verdict,
  restoration and retry conditions with explicit external service models.
  The exhaustive native rename check covers 289,000 ordered input graphs.
  [Wire tests](cache-wire.md) exercise the production serializer, mapped
  records, retained output and refusal paths. The Linux stamp proof
  covers arbitrary metadata values and saved bytes.
  [Dependency checks](link-dependencies.md)
  compare each successful warm cache with the current files and command.
  Lean proves the recorded paths plus the script suffice to reconstruct
  the supported inputs given their actual contents. Matching finite hashes
  alone cannot establish byte equality.
* [Static histories](link-history.md) exercise 107 successful pairs of
  actual incremental and fresh links, plus two rejected revisions. In
  the recorded run, reconstruction checked 25,322 source fields across all
  107 pairs. Three incremental images used a forwarding jump. The command
  replay needs no jump coordinates. A separate
  [thunk proof](../verification/LinkLayoutThunk.lean) cross-checks the
  native checker's coordinates. All pairs also run on the CPU.
* [Mixed RELR and RELA](relr-planner.md) handles a different ELF subset.
  `Planner.from_objects` computes whole-object retirement from accepted
  source revisions and checks the survivor and replacement decomposition.
  The [file transaction](../verification/RelrRustHistory.lean) executes
  retention and routing with [checked MIR bodies](relr-validate.md).
  The object strategy can legitimately issue more records than the
  minimum. Both agree on the observations.
* Existing [Rust movement proofs](static-relink-closure.md) cover
  publication, dependency lookup and field writing. They use specific
  cache and ELF contracts. There is no automated transfer of arbitrary
  Kani conclusions into Lean.
* [Rust binding](link-binding-mir.md) and [field repair](link-repair-mir.md)
  now use translations of the pinned compiler's MIR. The combined
  [step_eq](../verification/LinkBindingRepair.lean) proves agreement with
  the Lean revision policy, including route, bytes and cache. Replay runs
  this step. The proof assumes effective load order and uses the Lean
  planner for live fields, dependencies and reuse.
* [Driver dispatch](link-dispatch.md) checks normal Rust control flow.
  Only a fast decline can lead to full expansion. Some errors propagate
  directly, including a map replay failure after a successful patch.
  The proof checks which services are called. Their disk effects remain
  separate obligations.

## Limits and reproduction

The static checker expects regular objects followed by one ordered list
of indexed archive members, ordinary default-visible names, named
nonempty allocated PROGBITS contributions, and file-backed static
little-endian x86-64 output. It accepts ABS64, PC32, PLT32, 32, 32S
and PC64, with a surviving definition for each live relocation. The
command reader accepts the fixture's fixed warm flags, simple object
basenames, at most one GNU archive with a 32-bit index and short names,
optional `--gc-sections` and one optional `--defsym=setting=N` or
`-T file.ld`. The entire script must be `setting = N;` followed by a
newline, with a canonical unsigned decimal 64-bit value.

Forwarding is limited to a single retained entry for `target`. It needs a
zero-addend ABS64 pointer and accepts only such pointers, PC32 data words
with zero addend and E8 PLT32 calls with addend −4 for that name. The
E9 jump must reach the body in one hop. A separate replay pass checks
`.eh_frame` and `.eh_frame_hdr` for the fixture's fixed x86-64 CFI format.
It does not interpret general DWARF programs or machine instructions.
It does not compare padding, abandoned storage, every symbol-table byte
or every program-header field. The conclusions use the executable
reader's interpretation of ELF.

The [publication theorem](../verification/LinkDriver.lean) covers
arbitrary responses from both producer runs under an atomic publication
contract. A universal theorem about the unwrapped Rust driver would need to
show that every supported invocation supplies complete inputs and
metadata, makes the required fallback decisions and always passes the
certificate. The full driver, general script evaluator, Rust archive reader,
cache creation, OS, library contracts and compiler remain outside that
claim. The two ELF subsets have different placement and loader rules.
Combining their evidence does not establish a general dynamic linker.

Run these commands on Linux x86-64 with the pinned Rust compiler, Kani
0.68, Lean 4.12, GNU binutils, libxxhash.so.0 and a temporary filesystem supporting
execution and write leases. See [the native run](link-history.md) for
the optional exhaustive triples and [the image suite](relr-files.md)
for tool prerequisites.

```sh
python3 verification/link_cache.py
scripts/check-relr-proof.sh --images
```

The checks run in verification tools and test targets. No release code,
cache format or linker flags change.
