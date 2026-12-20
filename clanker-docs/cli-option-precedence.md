# Where CLI options go wrong

Keep the fast scanner. Give each option family one place that decides what the command requests, then check that the linker performs that request.

Bald already has two useful boundaries. The [ownership checks](cli-argument-ownership.md) ask which words an option consumes. The [backend checks](cli-backend-contracts.md) ask what the linker actually does. Between them, multiple handlers can interpret the same request. That middle step is where a typed request helps most.

For example, in `-o -mi386pep entry.o`, the second word is the output name. Bald already compares operand boundaries against an independent automaton for 2,255 LLVM rows and observes which original words the semantic parser dispatches. That protects against a driver switch hidden inside an operand. It cannot tell whether a valid request survives later defaults, reaches a writer, or invalidates a cached result.

The [evidence index](cli-proof-coverage.md) paired a production proof with a link comparison for 210 of 555 families at the start of this review. The new MinGW image-base check and the two ELF ordering families bring that to 213. An unlisted family can still have tests, and a listed family can have untested combinations.

## What the fixes tell us

| Example from the history | Rule worth preserving |
| --- | --- |
| `c7b68fccf7` fixed joined-only LTO levels, GNU clusters, and GNU `--print-output-format` incorrectly skipping the link. | A grammar decides which operands belong to a switch. A separate decision determines whether to print, link, or do both. |
| `478e784133` fixed a Mach-O `--print-symbol-order` request that was accepted but never written. `bd6a2ba09a` fixed its empty name. | Test file contents, an empty file, no file and an unwritable destination. All four can have different meanings. Test a cached relink too. |
| `f2e9afd684` and `d8c51a5260` fixed fatal errors on an unwritable Mach-O dependency ledger and GNU PE PDB. | Record the failure policy at the output consumer. GNU ld warns and keeps the image for this PDB error. LLVM fails the link. |
| `c3e7a2c255` carried ThinLTO index mode and the requested module list to the writer. | A single enum can express a normal link, indexing alone and indexing with a list path. A boolean and an independent path also permit an impossible fourth state. |
| `c6d06e7d17` fixed `-G`. GNU checks the number. ld.lld consumes an arbitrary operand. | Consuming a word need not imply validating it. Key the reader by driver and option. |
| `42fbfcf3f9`, `0c8f662fd8` and `8ff59264c9` fixed numeric bounds. | Model the reference reader's radix, signedness and width before converting to the storage type. For example, MinGW and ELF read different widths for `--error-limit`. |
| `6feaf8cab0` replaced a PE padding sentinel with disabled, machine default and explicit byte count. | Preserve explicit requests until the code that knows the target and whether padding is needed. |
| `9596c7523e` fixed lazy libraries inside a rescan group. | Snapshot positional state at the input. A global last-value rule would lose the group that owned it. |
| `66f2c34f1f` deferred validation for repeated LLVM options. `5e258863ae` fixed interactions between explicit optimizations and incremental defaults. | Resolve precedence at the consumer. Some inputs replace a request, some accumulate, and others only set a default. |
| `6a16661ad6` restored fatal GNU map-file errors after a comparison with an older system linker. | Record the reference version and check exit status and output existence together. |

These are distinct failure modes. Replacing the packed lookup tables would leave the precedence and output decisions in place. Keep the borrowed input path and the fast scanner. Migrate one option family at a time where the same rule is implemented in multiple places.

## A concrete failure across drivers

LLVM MinGW translates switches into lld-link arguments and appends the contents of `--Xlink`, including expanded response files. For example, both orders of `--image-base=bad` and `--Xlink=/base:0x150000000` produce a valid link. In both cases the COFF reader sees the valid base last. Bald used to store an error under `image-base`, then send the forwarded operand directly to the PE handler. Even two forwarded `/base` arguments could fail on the first one. The ordinary single-option edge survey cannot expose this interaction.

The regression check used the original implementation and a local baseline at `8109e8766b`, before the later COFF incremental and LTO changes on main. Seven of nine forwarding tests, two COFF order-file tests and six additional ordering tests failed there. All seventeen passed with the initial changes. These are test cases, several of which exercise the same bug. The old parser validated an overwritten version, tried to open a superseded order file and rejected an empty `/mapinfo:` even when the user had requested no map.

An exploratory set of 924 x86-64 commands combined repeated COFF assignments, forwarded spellings, version histories and conditional outputs. Compared with LLD 23.1.5, the preinstalled release differed on 175 commands. The changed build agreed on all 924, plus 168 incomplete spellings and 1,026 additional subsystem and version histories. The comparison checked success or failure and, on success, the image base, alignments, version fields and subsystem ID. Several commands expose the same defect. The release was already installed in the workspace. The performance comparison below uses a separate build from a known commit.

The forwarded path also used to dispatch words without checking the COFF grammar first. A bare `/base` names an input. A bare `-base` warns and is ignored. Only a spelling with the colon can supply the base. Trying to parse the first two as values meant a later assignment could hide a missing input. Both routes now use the grammar lookup and the same rule for unmatched words, preserving the original prefix. A lone `-` is an input.

[`MingwAction`](../crates/bald-args-pe-compat/src/lib.rs) distinguishes options handled by the driver, translated COFF words and verbatim `--Xlink` words. For example, `--delayload=user32.dll` and `--Xlink=/delayload:user32.dll` both produce `/delayload:user32.dll`. Only the second word belongs at the end. The parser makes that decision by matching the action. It no longer splits the same option a second time to recover how it was spelled.

The shared COFF handler now applies the same replacement rule to direct and forwarded arguments. The translation identifies the destination. Only a handler that claims a word can replace a COFF error. An unrecognized argument, a different destination, or a slash-looking filename cannot erase one. MinGW itself checks `--error-limit` and `--icf`, so a later COFF argument cannot rescue those errors.

Choose the representation by what the handler does.

* For scalar assignments, defer a failed conversion under its destination and let a later complete assignment replace it. Look up the destination only on a failure or while an error is pending. This avoids a second lookup for precedence on the successful path. The borrowed `Occurrence` carries the spelling and grammar. The parser can report an error against that occurrence without naming its slot.
* For composite operands, keep the original text until the winners are known. With no standalone version switch, the last MinGW subsystem provides the whole version. With any OS or subsystem component switch, each component has an independent history. In `--subsystem=bad:7.2 --subsystem=console --major-os-version=8`, the winning name is console and the winning subsystem version is 7.2. The invalid name is never validated.
* For an observable action, defer the action itself. Check the active operands before opening the winning `/order:@file`. Only that file is an auxiliary input whose bytes contribute to the cache hash. An unreadable file must not hide an invalid stack size. Discarding an error after opening the wrong file cannot undo the read.
* For conditional outputs, resolve the output first. `/pdbpagesize` only matters when writing a PDB. Every `/mapinfo` value matters with a map, so a later valid value cannot cancel an earlier invalid one. The private error owner distinguishes those cases. The parser uses occurrence handling and specific operations for a disabled map or PDB. The old string-based `Deferred::replace` and `Deferred::defer` entry points remain available but are deprecated.

## A file is a request before it is an input

The same failure occurs across drivers. Given `--symbol-ordering-file=missing --symbol-ordering-file=order`, ld.lld opens only `order`. Bald tried to open `missing` first. Even a readable superseded file was recorded in the cache fingerprint. Storing the error and forgetting it later would still add a false dependency.

[Ordering requests](../crates/bald-args-state/src/ordering.rs) keep that decision in the parser. ELF and COFF use the same rule, with separate state for their own spellings. The states below depend on what was requested. No file has been opened yet.

| Command history | What reaches the reader |
| --- | --- |
| Another symbol list or another call graph | The last path of that kind |
| A symbol list and a call graph in either order | A conflict, even if a file is empty, a path is missing or sorting is disabled |
| Just a call graph, with profile sorting disabled | No ordering input |
| Just a call graph, with sorting enabled again | The winning graph |
| A request that exits after help | No ordering input |

On COFF an invalid stack or heap size still takes priority over the ordering conflict. An explicit `/order` takes its list from `@file`. On Mach-O, a new `-order_file` starts a fresh list. An empty path clears it. Bald also implements the older `-sectorder` which appends to that list. Pinned ld64.lld consumes those three operands but ignores the contents. The [Mach-O survey](../scripts/verify-macho-compound-operands.py) preserves that deliberate difference.

The [Kani harness](../crates/bald-args-state/tests/ordering.rs) compares the production selector with two independent records of the latest path. Each of three positions can be absent, a symbol list or a graph. The last path is empty. Sorting can be on or off. After taking the selected request there must be nothing left to read. All four coverage goals were reachable. This checks selection within the stated bound. File access and ordering in the image are checked separately.

The [parser regressions](../crates/bald-args/tests/arguments/order_inputs.rs) check file names, contents, conflicts and whether a discarded graph changes the fingerprint. The [link comparison](../scripts/verify-cli-ordering.py) compiles two x86-64 functions that return different constants. It finds both constants in the image and checks which function comes first. Checking the exit code alone would miss a linker that accepted the option and kept the original function order.

## Reviewing the next option

For a new valued option, identify the owning driver and the backend field or observable action. Check the following histories through the public parser. Use a real link for the effect that matters.

| History | What it catches |
| --- | --- |
| Invalid then valid, valid then invalid, and invalid then unrelated | Wrong replacement policy or accidental suppression of another error |
| Two valid values with distinct effects, including omitted, empty and explicit zero where supported | A stale field left by the first occurrence |
| Alias or translated form, forwarded form, and both orders | Different names for the same consumer or validation in the wrong driver |
| An option-looking operand, a missing operand and a response file | A scanner reinterpreting a value or a handler skipping a required word |
| Output disabled, enabled, then overridden | Early file access, stale side outputs or an incorrect cache dependency |

For a report, start with [`SideOutput`](../crates/bald-args-common/src/side_output.rs) or [`IndexOnly`](../crates/bald-llvm-lto-types/src/index_only.rs) as a model. Both keep the state private and name the transitions. Have the writer and the decision to reuse an existing link consult the same resolved request.

If a driver explicitly ignores an option, keep its operand consumption and warning in the test. For an active request, assert that the file is created at the selected path even after a second identical invocation with that file removed. An assertion on parsed arguments alone would have passed on the broken Mach-O implementation.

For numeric options, the next useful change is to name the exact reference reader at the handler and derive boundary cases from that reader. Keep GNU saturation and LLVM overflow rejection separate. For side effects, look for more handlers that open a path or append to auxiliary inputs before precedence is final. First establish whether repeated operands accumulate or replace. For example, Mach-O export lists accumulate while an order file replaces the list. A scalar error slot alone is safe only if a successful replacement supersedes every effect of the failed occurrence.

## Checks for the new behavior

The link counts, proof results and instruction counts here describe the initial implementation. The parser has since been adapted to changes on main, including two more LTO cases in the public parser matrix. Repeat these checks on the current branch before relying on the measurements.

The [public parser test](../crates/bald-args/tests/arguments/last_wins.rs) runs three histories for each of 44 driver and destination combinations, covering 18 ELF, ten MinGW and 16 COFF cases. It tries a good and bad operand in both orders, then a bad operand followed by an unrelated good one.

It checks the fixture list against the three spelling inventories and the production policy. A new destination present in both needs a fixture. This cannot catch a missing policy entry. The [forwarding tests](../crates/bald-args/tests/arguments/mingw_forwarded.rs) also check input ownership, unrelated errors, translated values and the set of auxiliary inputs.

The [bounded Kani check](../crates/bald-args-last-wins/tests/precedence.rs) begins with a failed MinGW image base. A COFF handler then sees a base or an alignment and can accept, reject or decline the word. The check compares the identity and order of every remaining error. The handler verdict is symbolic. Actual number conversion is covered by the real links. The existing conflict proof still runs on the original harness. Resolving the map name after ordering conflicts avoids evaluating file naming on this error path.

Those tests exercise Bald's policy. There are intentional differences from the reference. For example, Bald reads a numeric MinGW `-O` as a hint for incremental linking while LLVM MinGW ignores arbitrary joined text. The [edge survey](../scripts/verify-cli-edge-values.py) checks individual values against the references. Its thread-count exceptions now cover only counts above Bald's 4,096-worker limit. They used to allow any rejection on some spellings.

LLVM MinGW takes the code-generation level from the suffix of `--lto-CGO`. An empty suffix leaves the next word available as an input or a later assignment. For example, `--lto-CGO 2 --lto-CGO01` selects level 1 and keeps the file named `2`.

Bald [uses MSVC code generation](../crates/bald-args/tests/arguments/bald_driver_extensions.rs) for `/LTCG`. LLD ignores unknown modes and an empty `/LTCGOUT:`. The survey requires Bald to reject those exact samples. It leaves supported modes such as `/LTCG:INCREMENTAL` free of exceptions.

| Reference check | What it measures |
| --- | --- |
| [Edge values](../scripts/verify-cli-edge-values.py) | 18,270 cases in seven grammars with zero unexpected outcomes under the current exception list. A reference that crashes or exhausts memory cannot establish the correct result. |
| [Order files](../scripts/verify-cli-ordering.py) | 94 comparisons with ld.lld, lld-link, LLVM MinGW and ld64.lld. The checks cover overwritten files, conflicting requests, help, disabled graphs and the order of the linked functions. |
| [Side outputs](../scripts/verify-cli-side-outputs.py) | 1,097 links checking which files exist, what they contain and when the image goes to standard output. |
| [MinGW forwarding](../scripts/verify-pe-size-options.py) | 240 comparisons across five translated settings, four COFF prefixes, two driver entry points and both PE widths. Each checks both orders of matching assignments and an unrelated assignment. |
| [Competing diagnostics](../scripts/verify-pe-size-options.py) | 712 cases combining error limits, conflicting flags, malformed sizes, ordering and early exits. |
| [PE versions](../scripts/verify-pe-version-options.py) | 1,060 header comparisons including 192 from the spelling inventories. The new histories exercise overwritten invalid names and components, both forwarding orders and question prefixes. |

The [PE link tests](../crates/bald/tests/pe_coff_links/lld_mingw_driver.rs) check the exit status and actual image, PDB and map files in fresh directories. The header test reads the image base, file alignment, OS and subsystem versions and subsystem ID after a forwarded response file or a mixed version history. The [version proofs](cli-backend-contracts.md#pe-version-fields-and-mingw-subsystem-precedence) cover numeric setters and header writing. The new component selection logic is covered by the link and parser tests.

## Reproducing the checks

The references were the pinned Rust toolchain's LLD 23.1.5 and GNU ld 2.44 on x86-64 Linux. For GNU PE use a MinGW build. The host's multi-emulation GNU ld had the same version and could link PE, but lacked `--pdb`.

On Linux, run large link surveys under the repository’s child subreaper. Bald can return to the caller while a child cleans up. A container with `tail` as PID 1 accumulates exited children until even serial links can fail to start a thread.

```sh
cargo build --locked --profile ci-test -p bald
cargo test --locked -p 'bald-args*' -p bald-driver-options -p bald-response -p bald-wasm-args
cargo test --locked --profile ci-test -p bald --test pe_coff_links -- xlink lld_mingw_driver order_file
cargo kani --tests -p bald-args-state --harness file_requests_conflict_by_kind_and_only_read_the_active_winner
cargo kani --tests -Z stubbing -p bald-args-last-wins --harness forwarded_assignment_only_replaces_a_translated_base_when_claimed_and_matching
export BALD_REFERENCE_GNU_LD="$(command -v ld.bfd)"
export BALD_REFERENCE_MINGW_LD="$(command -v x86_64-w64-mingw32-ld)"
python3 scripts/test-subreaper.py python3 scripts/verify-cli-edge-values.py --linker target/ci-test/bald --jobs 2
python3 scripts/test-subreaper.py python3 scripts/verify-pe-version-options.py --bald target/ci-test/bald --gnu-ld x86_64-w64-mingw32-ld
python3 scripts/test-subreaper.py python3 scripts/verify-pe-size-options.py --bald target/ci-test/bald --gnu-ld x86_64-w64-mingw32-ld
python3 scripts/test-subreaper.py python3 scripts/verify-cli-side-outputs.py --linker target/ci-test/bald --mold mold
python3 scripts/test-subreaper.py python3 scripts/verify-cli-ordering.py --linker target/ci-test/bald
python3 scripts/test-subreaper.py python3 scripts/verify-macho-compound-operands.py --linker target/ci-test/bald
```

## Parser cost

Build the same [example](../crates/bald-args/examples/parse_cost.rs) against both revisions. From the branch root, with a current `origin/main`, this builds the merge base in a temporary worktree and keeps its artifacts separate from the branch. Pick a quiet CPU in place of `2`.

```sh
set -eu
bench=$(mktemp -d)
git worktree add --detach "$bench/base" "$(git merge-base HEAD origin/main)"
example=crates/bald-args/examples/parse_cost.rs
mkdir -p "$bench/base/$(dirname "$example")"
test ! -e "$bench/base/$example"
cp "$example" "$bench/base/$example"
(cd "$bench/base" && cargo build --target-dir "$bench/old" --profile ci-test --locked -p bald-args --example parse_cost)
cargo build --target-dir "$bench/new" --profile ci-test --locked -p bald-args --example parse_cost
before="$bench/old/ci-test/examples/parse_cost"
after="$bench/new/ci-test/examples/parse_cost"
taskset -c 2 python3 scripts/bench-cli-parse.py "$before" "$after"
```

The [timing script](../scripts/bench-cli-parse.py) runs 24 pairs for each row below. It balances which binary goes first. The example constructs the arguments and warms up with 100 parses before starting its timer. The timed loop includes parsing and dropping the result. It checks every invocation reaches the link stage. No files are linked. The script prints median nanoseconds per parse for each binary and a geometric mean of paired candidate-to-baseline ratios with a 95% interval per row. A ratio above one means the candidate is slower. Run the same binary on both sides to check host noise.

For instruction counts, omit the fourth argument to the example. That runs just the 100 untimed parses. The second argument repeats a five-option group after the initial inputs and driver selection. The optional third argument adds distinct object paths. Each group contains common valid options, including a worker count.

```sh
for binary in "$before" "$after"
do
    taskset -c 2 valgrind --tool=callgrind --callgrind-out-file="$bench/parse.%p" "$binary" mingw 64
    taskset -c 2 valgrind --tool=callgrind --callgrind-out-file="$bench/parse.%p" "$binary" mingw 1 320
done
```

After the comparison, remove the copied example with `rm "$bench/base/$example"` and the temporary checkout with `git worktree remove "$bench/base"`. The build outputs and Callgrind profiles remain under `$bench`.

### Historical instruction counts

The historical comparison below predates the optional timing mode. It used the local baseline `8109e8766b`. Callgrind 3.24 counted guest instructions including startup. Each column is the median of three runs pinned to one CPU. The order of the two builds alternated between pairs.

For these measurements Cargo built both parser libraries in the `ci-test` profile. To fit the container's process limit, I compiled the identical example directly against each build with Rust 1.100.0, optimization level 3 and the profile's 16 codegen units. Repeating the measurement with one codegen unit for the example also reduced instruction counts on all six option cases and kept the three file-heavy changes below 1%.

| Driver | Groups | Extra files | Before | After | Change |
| --- | ---: | ---: | ---: | ---: | ---: |
| ELF | 1 | 0 | 4,330,964 | 4,264,637 | −1.5% |
| ELF | 64 | 0 | 126,021,876 | 119,653,309 | −5.1% |
| ELF | 1 | 320 | 13,770,582 | 13,736,175 | −0.2% |
| MinGW | 1 | 0 | 4,644,240 | 4,625,661 | −0.4% |
| MinGW | 64 | 0 | 125,378,219 | 111,333,008 | −11.2% |
| MinGW | 1 | 320 | 13,049,045 | 13,147,794 | +0.8% |
| COFF | 1 | 0 | 4,079,078 | 3,983,351 | −2.3% |
| COFF | 64 | 0 | 95,840,195 | 88,474,268 | −7.7% |
| COFF | 1 | 320 | 12,502,909 | 12,439,182 | −0.5% |

Long option lists deliberately repeat options and benefit more from skipping redundant conversions. The three file-heavy cases changed by less than 1% in either direction, including a 0.8% increase on MinGW. These measurements include assembling the winning MinGW subsystem option. They do not measure malformed input or end-to-end link latency.
