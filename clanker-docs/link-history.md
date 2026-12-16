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
both executable images, including the ranges of moved functions.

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
Each must fail for its expected reason. No damaged file is executed.

## Reproduction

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
rechecking the audit definitions. With those modules on `LEAN_PATH`,
the following also replays layouts and runs the negative controls,
then checks the command manifest. Keep the snapshot directory outside
the checkout. Use an absolute temporary path without spaces.

```sh
work=$(mktemp -d /dev/shm/link-history.XXXXXX)
python3 verification/link_history.py --linker target/debug/bald-elf \
  --work-dir "$work" --lean --manifest "$work/links"
lean -DwarningAsError=true --run verification/LinkReplay.lean < "$work/links"
```

These histories test the production driver, cache and machine execution for
specific inputs. They do not quantify over all possible histories of Rust
driver decisions, arbitrary cache damage, data races or crashes. The Lean
proofs generalize the stated resolution, validation and repair rules.
