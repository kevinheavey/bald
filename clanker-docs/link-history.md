# Checking the static x86-64 linker across revisions

[The native driver](../verification/link_history.py) links each revision twice with
the same production binary. One invocation retains an output, a cache and the
linker's placement records. The other starts without an output, disables both
caching and incremental layout and links the same current inputs. Each new
process runs with a single worker. The fixture disables elapsed-time backoff
so that a slow machine can still exercise the mandatory patch paths.

## Observable behavior

Two callers each invoke a function three ways. They make a direct call through
a PLT32 relocation, call through an absolute 64-bit pointer, and reconstruct the
address from a PC32 displacement in data. The program writes all six results
as separate 64-bit words. Both executions must produce the vector predicted by
the input construction. In assignment tests the program also writes the
absolute symbol value.

The checker independently reads load mappings and symbols. It checks the entry
point, winner's binding, collection of an unused section and emitted relocation
fields. Callers of the same function must agree on the pointer value. An old
public entry may contain an x86-64 near jump to a moved body. Such an entry
must point directly at the selected body, even if the output symbol table now
lists the body address. Checking only equality to the symbol table address
would reject these working links.

## Histories

| History | Coverage |
| --- | --- |
| Movement | Growth of a four-byte weak function, promotion by a new strong definition, edits to both providers, duplicate and undefined symbol errors followed by recovery. Growth and promotion must move the body and use the incremental path. The LLD driver must preserve the previous executable byte for byte on both errors. |
| Selection | Competing COMDAT groups, changes of order and section GC, changes to archive members and archive order, addition and removal of a direct definition ahead of the archive. |
| Configuration | A symbol assignment changes on the command line, moves into a linker script, changes at the same script path and reverts. Each revision must take the full link route. |
| Stale artifacts | Replay an older executable, cache, placement record and snapshot of all three, remove the executable or cache, and truncate the cache. After each disruption, the unchanged source must still give the latest result and the next edit must patch. |
| Winner changes | A de Bruijn walk covers all 64 ordered pairs of eight revisions in one history. The revisions change weak and strong candidates, function size and the second caller's dependency. Repeated states require a null hit. The optional longer walk covers all 512 ordered triples. |

The default run on Linux exercised 107 successful pairs and two error
revisions. It observed 65 full links, 10 null links, 10 patches and 22
replacements. Three of the incremental images used forwarding jumps. Totals
describe one run. The driver checks routes where needed by each test and
allows valid fallback elsewhere. The optional native run checked 556 successful
pairs, including 26 images with forwarding jumps, and both errors.

## Fresh Lean links

With `--lean`, [LinkHistoryReference](../verification/LinkHistoryReference.lean)
also builds a new executable for every successful revision. It reads the
captured command, ordered objects, original archive, GC switch and setting
assignment (including the one-statement script). The [reference linker](link-reference.md)
chooses its own winning definitions and layout without access to either
Bald output or any cache. The driver runs each byte-identical incremental Lean file in a separate
process and requires the same exit status and output words as both Bald runs.
Duplicate definitions and undefined symbols must fail at resolution in Lean too.
The `rejected` theorem connects that failure to preservation of the previous
Bald executable.

The `publication` theorem connects a decoded, accepted record and a
successful comparison to the bytes of a valid fresh Lean link.
The history audit recovers the placement of its ordinary sections from
that file. Both images agree on live fields and their winning input
definitions. For a forwarded image the proof also relates the actual
redirected fields to the fresh observations. The `promotion` theorem
follows the same live PLT32 call across two revisions, first to the
weak winner and then to the added strong definition. It rules out every
cache row that would still return the weak winner. Following a retained
entry in the repaired image reaches the new definition.

The recorded command requests `--eh-frame-hdr`. Lean builds a compact
frame stream and search index. The history checker decodes both Bald
indexes and the Lean index against the live input ranges at their own
placements. The [unwind theorem](../verification/LinkHistoryProofs.lean)
shows that searching for the same instruction offset in a live input
returns that input's range on both sides, even after movement.

## Incremental ELF writes in Lean

[LinkDelta](../verification/LinkDelta.lean) computes a physical write queue from
the previous file and the new plan. It resizes the file, skips matching
fields at their new offsets and clears nonzero bytes in newly exposed
gaps. A sorted pass finds the gaps even when the fields arrive out of order.
`patch_exact` proves that, for any old file and any disjoint, in-bounds
plan of byte writes, executing the queue produces the entire file that
a fresh writer would build from zero. `patch_null` proves the queue is empty
exactly when resizing alone suffices. [The cell adapter](../verification/LinkDeltaCells.lean)
also proves equality on malformed layouts, including overlapping entries
and out-of-range writes. These proofs concern the Lean writer. Bald can use
different placements, padding and store boundaries.

[The static planner](../verification/LinkDeltaImage.lean) uses the current
reference placement, the [lifted COMDAT and binding rules](link-comdat.md)
and the [Rust writer contract](link-repair-mir.md) to plan the update.
Its inputs are the previous file, arbitrary binding cache rows and the
new source, placement and directory. It recomputes input selection and
placement on every edit. No serialized reference file supplies the stores.

[Static.edits](../verification/LinkDeltaStatic.lean) quantifies over all finite
sequences of ordinary `LinkReference.link` and `Runtime.link` requests, with
arbitrary initial bytes and speculative rows at each step. It proves
equality of the entire ordered list of results, including exact diagnostics,
and the file visible after each prefix. There is no successful-validation
hypothesis. [The transaction](../verification/LinkDeltaHistory.lean) carries
a proof that the actual patch ran on the preceding bytes. Any number of
failures leaves both the cache and file intact.

[Frontend.edits](../verification/LinkDeltaFrontend.lean) extends the
history result to the static CLI after input preparation. It uses
the same section ranges, automatic constant pooling, runtime profile,
architecture plans and declared program headers as a fresh command.
A command can switch architectures, change its linker script or start
from a damaged predecessor. [The installation proof](../verification/LinkDeltaFrontendProofs.lean)
also derives the selected image check, reuse conditions for every
updated cache row and an empty queue on a retry. File reads, argument
handling and writing a new executable remain outside the theorem.

[Command replay](../verification/LinkHistoryDelta.lean) specializes this
result to the captured invocations. The executable runs both paths, checks
byte equality, and emits the incrementally written file for execution.
The controls start again from the exact last good file, a truncated file
and a longer damaged file. They require two subsequent resolution errors
to preserve the repaired file and a retry to issue zero stores. To choose
an arbitrary initial file for the Lean writer, use `LinkReplay --baseline FILE`.
Bald's different-layout comparison still uses recovered physical fields.
Its `publication` proof derives agreement from the two independent audits.

[Dynamic repair](link-dynamic.md#rebuild-from-a-previous-image) uses the
same queue of stores for shared libraries and executables. The result covers a
whole project over any finite edit history, with a separate previous
file at each path and freshly resolved providers after every edit.
[Dynamic histories](link-dynamic-history.md) check the Rust writes,
current loader scope and the results of bound calls at each step.

## Keeping old section addresses

[The retained-layout writer](../verification/LinkRetained.lean) handles
ordinary x86-64 `LinkReference.link` requests. Recompute the current job,
including archive selection and collection. The previous file,
binding cache and section reservations can be arbitrary. An input slot
is identified by its current object ordinal and section index. A name,
flag, alignment or storage mismatch invalidates the reservation.
The old slot supplies no definitions, labels or input bytes.

[The planner](../verification/LinkRetainedSlots.lean) rounds new ordinary
contributions to 32 bytes. It can extend a reservation across a retired
slot to keep its next neighbor in place. Each contribution has at most
63 bytes of extra capacity, even with malformed old addresses. It leaves
zero-size anchors and a single frame contribution intact. Multiple frame sections, scripts,
mergeable constants and other unsupported reservation cases use the
canonical sparse writer. If any reused slot would move in either file
or virtual coordinates, the entire proposal falls back.

The fast path preflights canonical feasibility without building that
file. It checks the proposed input plan, then emits only the sparse
writes for the new layout. [The mapping proof](../verification/LinkRetainedPlacement.lean)
uses the permutation of live sections and the bound on each original
size to transfer the executable contract to the original job. It covers
the entry point, load permissions, alignment, separation and zero-fill.
Neither a candidate audit nor a comparison with a fresh output is
required to accept the repair.

[Agreement](../verification/LinkRetainedAgreement.lean) covers both
possible outcomes. An error has the exact fresh diagnostic. A success
agrees with the independently placed fresh output on all live fields
and winners, and carries the write queue applied to its predecessor.
[Histories](../verification/LinkRetainedHistory.lean) proves this for
each step of every finite edit list. After any number of failures, a
reused slot keeps the file offset and virtual address of the last
successful publication. This guarantee is about the Lean reservation
policy. Bald can use different capacities and move different sections.

[The translated section writers](../verification/aeneas/LinkBatchRetained.lean)
also cover each successful result of the retained-layout linker,
including retries. `LinkRetained.at_edit` starts at the physical input
tables, takes the file after the preceding edits as its patch base and
connects both the retained and ordinary placements to the loaded bytes.
This uses the same input buffer and symbol count bounds as the fresh
writer. The LLD result assumes ordinary uses. On histories accepted by
the whole-section checker, `LinkHistoryNative.Sections.retained` covers
the native and runtime placements too. For any slot metadata and
padding the two ordinary planners either both refuse with the same
message or supply both additional placements and their writer proofs.

[Command replay](../verification/LinkRetainedReplay.lean) exercises
this writer alongside incremental and cold Bald and the ordinary
fresh Lean linker. [The native comparison](../verification/LinkRetainedNative.lean)
recovers the actual placements and checks physical fields, including
the five-byte near jump and all its uses on a forwarded link.
`Installed.calls` proves that following the native entry and reading
the two Lean calls reaches the same chosen definition at their own
addresses. For images with a frame, replay uses the native unwind
index to locate the surviving record after retirement. Ordinary Lean
images contain the frame bytes. The test separately constructs and
checks a fresh runtime image with the compact search index.

[The test](../verification/link_retained_history.py) ran 31 successful
edits and two consecutive refusals. On 24 successes the reservation plan
worked, and on nine the addresses differed from the fresh Lean layout.
Both callers stayed in place when the weak definition grew, outgrew
its slot and lost to a strong replacement. The test checks that the
vacated region is cleared, collection can force fallback, retry needs
no stores and zero-size symbols keep their alignment. It exercises
truncated and damaged starting files and rejects a damaged forwarding
jump and two different forged rollback histories.

[Four more edits](../verification/link_retained_bss.py) grow and shrink a
zero-filled object with 128 KiB alignment inside a 32-byte reservation.
The slot stays fixed. Both callers read its first and last live bytes.
For a zero-file-size load with its offset past EOF, the proof recovers
a nonempty input at the required alignment. An empty anchor cannot
become the owner by acquiring padding. The test also moves the start
of the anonymous mapping back by 64 KiB. Replay and execution succeed
both with the reservation and with the mapping ending at the last live
byte. Replay rejects a one-byte shortfall, a higher unsupported alignment
and a later congruent offset.

## Recovering from an untrusted native plan

[LinkGuard](../verification/LinkGuard.lean) accepts a current ordinary
x86-64 request and a proposed Bald route and store plan. It starts with
the last file it actually published. A full link can supply a candidate
file. An in-place patch, a replacement or a null hit can only use the
[recorded operations](link-observer-build.md#from-a-repair-decision-to-a-fresh-link)
on that predecessor. For a null hit it rechecks the previous placement
against the current inputs. For the other routes it recovers an address
for each contribution from the candidate, including an intact live FDE
past a retired slot. The load mapping and every live byte must validate.
The guard also checks that a canonical placement is feasible without
serializing a second executable.

A failed attempt discards the speculative bytes. The retained writer
then runs on the original file and binding cache. This handles stale
predecessors, bad store extents, changed winners, missing symbols in an
output directory and unsupported placement hints. A correct native
image can take this fallback too, for example when several frame records
share a single physical CIE.

[The history theorem](../verification/LinkGuardHistory.lean) covers every
sequence of these requests and proposals with arbitrary initial bytes
and cache entries. It requires no prior acceptance of a trace. At every
position the result is the same refusal as a fresh ordinary link, or
[an implementation of the same job](../verification/LinkGuardAgreement.lean)
with the same live definitions and observations. Both the binding rows
and the next placement refer to the new job. Any series of refusals
preserves the state. An unchanged retry of a successful request works
by a null hit even after sparse recovery.
[The store theorem](../verification/LinkGuardStores.lean) identifies
the exact queue and the source of each live byte on updates.
[The translated section writers](../verification/aeneas/LinkBatchGuard.lean)
apply to both layouts under their usual addressability bounds.

[The test](../verification/link_guard_history.py) withholds both final
images from [the replay](../verification/LinkGuardReplay.lean) on every
fast proposal. It executes all 26 accepted native proposals and 17
successful recovery steps. The recovery walk starts with a damaged file,
retries after a refusal, substitutes an empty patch for a changed
function, then supplies a real replacement for the superseded predecessor.
It also truncates each kind of queue and proposes a false null hit.
Six updates must use sparse recovery. Repeating the false null after
recovery must succeed without a write. A final real in-place patch and replacement must both succeed.

This policy uses the ordinary `LinkReference.link` contract. A
[second guard](link-observer-build.md#runtime-recovery) takes the actual
driver evidence, including cache bytes and dependency notes. It supports
forwarding jumps, checks both unwind indexes against the live ranges
and recovers with the sparse `Runtime.link` writer. The two guards are
Lean consumers. Parsing the outer capture files, filesystem publication
and unguarded decisions in the stock driver remain outside their proofs.

## Thin archive edits

[The thin archive history](../verification/link_thin_history.py) keeps the
index file unchanged while rebuilding external GNU archive members. It
edits the winner, edits a dormant member, grows a member beyond its
recorded size, reverses the member order, switches on GC and reverts.
Three same-size edits must patch the old output. Each time the Lean
auditor first rejects the previous executable against the changed member.
After an edit to a dormant member that same check must still succeed.

Each of the eleven revisions runs the repaired Bald image, a cold Bald
image and a fresh Lean image. The checker reads the PLT32, PC32 and
absolute fields in all three files. Lean also audits both Bald files
using the thin archive's external snapshots. These inputs have no frame
records and use the ordinary static audit separately from command replay.

[A second walk](../verification/link_anonymous_history.py) changes a member
with no symbol table between regular and thin archives. The caller reads
both ends of a live section through `__start_packets` and
`__stop_packets`. It stays unchanged as the payload grows across pages
and shrinks again. Every edit checks the range and the loaded bytes in
both Bald files and compares the two Lean writers byte for byte.
Twice the driver drops `--whole-archive`, checks that the failed lookup
preserves the last publication and retries the successful command.

## Replay in Lean

[LinkLayoutReplay](../verification/LinkLayoutReplay.lean) reads pairs of actual
files with field coordinates recovered by Python. The default walk supplies
1,296 relocation fields per side. This includes the three images using
forwarding jumps. [LinkHistoryAudit](../verification/LinkHistoryAudit.lean) separately
reconstructs ordinary input sections from object bytes and audits both
executables. Its manifest covers all 107 successful pairs and both rejected
revisions. If direct placement fails, Lean tries a single forwarding entry.
It recovers the entry from a source pointer and the jump offset from
PT_LOAD. The next repair starts from the actual published bytes, including
the jump. The default run checked 25,322 live source fields, plus the
opcode and displacement of each of the three jumps. With `--triples`,
Lean reconstructed 129,410 source fields across 556 pairs, including
26 forwarded images, and verified both refusals.

Each manifest line records the observed route, output and
reference paths (before and after paths on rejection), a snapshot directory
and the warm process arguments excluding argv[0]. Lean opens the named
objects, archive and script there. It checks the GNU index against the
actual members and derives GC and the assignment from the command and
script. The fixture remains responsible for capturing the invocation and
files faithfully. Each successful snapshot includes the
[validated dependency paths](link-dependencies.md). Lean checks them
against the command, then checks [unwind ranges](link-unwind.md) in
all three executable images, including the ranges of moved functions.

The driver damages each of the twelve fields in the promoted image separately
and requires rejection by the Python checker. The Lean controls change a
direct call, a pointer, a relative word, an opcode, the entry point, segment
permissions and one provider's input instruction. They also change the GC
switch, add an unknown option, change a flag assignment, alter or extend
the script, and corrupt the archive index offset or symbol name. Both
replays check damage to the near jump opcode and displacement. Command
replay also checks a redirected call, a relative word and an unrelated
field in the same image. Rejection controls replace both snapshots with
the same stale image, then separately replace just the after image.
A changed stack note requests an executable stack in both a successful
and a rejected snapshot. Only the fresh reference profile rejects that
request, so these controls catch skipped links and unrelated refusals.
Each control must fail for its expected reason. No damaged file is executed.

## Reproduction

[The combined audit](../verification/LinkHistoryAuditAll.lean) imports the
static, dynamic, TLS, guard, architecture and patch proofs. In addition
to the named results in each group, it checks all imported theorems in
the incremental modules it lists, including private helpers. Their only
permitted axioms are propositional extensionality, classical choice and
quotient soundness. To run the audit alone, set `LEAN_PATH` to an empty
build directory and run the following command from the repository root.

```sh
(cd verification && python3 ../scripts/compile-lean.py --deps LinkHistoryAuditAll)
```

Use GNU as and ar on x86-64 Linux. Snapshot runs also need GNU readelf,
`/proc/self/status` and `libxxhash.so.0` with XXH3 support. The work directory must support native
execution and in-place writes with leases. OverlayFS can force fallback and
will fail the mandatory patch checks. For example, on an executable tmpfs
with sufficient space, run the native suite with

```sh
cargo build --locked -p bald-elf --no-default-features
TMPDIR=/dev/shm python3 verification/link_history.py --linker target/debug/bald-elf
```

Add `--triples` for the longer walk. The proof script builds
`LinkHistoryAudit` once, so each negative control can run
[LinkReplay](../verification/LinkReplay.lean) in a fresh process without
rechecking the audit definitions. With the pinned toolchain, these commands
build the required modules and save a manifest for independent replay.
Keep the snapshot directory outside the checkout and use an absolute
temporary path without spaces.

```sh
work=$(mktemp -d /dev/shm/link-history.XXXXXX)
export LEAN_PATH="$work" BALD_LEAN_BIN="$work"
(cd verification && python3 ../scripts/compile-lean.py --deps LinkHistoryProofs LinkLayoutReplay --exe LinkReplay)
python3 verification/link_history.py --linker target/debug/bald-elf \
  --work-dir "$work" --lean --manifest "$work/links"
# Optional offline replay without executing any images
"$work/LinkReplay" < "$work/links"
```

To run the reservation and rollback checks separately in that workspace,
use the same pinned toolchain and build the retained-layout replay.

```sh
(cd verification && python3 ../scripts/compile-lean.py --deps LinkRetainedProofs --exe LinkRetainedReplay)
TMPDIR=/dev/shm python3 verification/link_retained_history.py --linker target/debug/bald-elf
```

For the separate thin archive walk, build the reference executable too.

```sh
(cd verification && python3 ../scripts/compile-lean.py --deps LinkReference --exe LinkReferenceMain)
TMPDIR=/dev/shm python3 verification/link_thin_history.py \
  "$LEAN_PATH/LinkReferenceMain" --linker target/debug/bald-elf
```

These histories test the production driver, cache and machine execution for
specific inputs. They do not quantify over all possible histories of Rust
driver decisions, arbitrary cache damage, data races or crashes. The Lean
proofs generalize the stated resolution, validation and repair rules.
