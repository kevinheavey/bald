# Where CLI options go wrong

Keep the fast scanner. Give each option family one place that decides what the command requests, then check that the linker performs that request.

Bald already has two useful boundaries. The [ownership checks](cli-argument-ownership.md) ask which words an option consumes. The [backend checks](cli-backend-contracts.md) ask what the linker actually does. Between them, multiple handlers can interpret the same request. That middle step is where a typed request helps most.

For example, in `-o -mi386pep entry.o`, the second word is the output name. Bald already compares operand boundaries against an independent automaton for 2,255 LLVM rows and observes which original words the semantic parser dispatches. That protects against a driver switch hidden inside an operand. It cannot tell whether a valid request survives later defaults, reaches a writer, or invalidates a cached result.

At the start of this review, the [evidence index](cli-proof-coverage.md) paired a production proof with a link comparison for 210 of 555 families. An unlisted family can still have tests, and a listed family can have untested combinations.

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

## Two ways to lose a request

LLVM MinGW translates switches into lld-link arguments and appends the contents of `--Xlink`, including expanded response files. For example, both orders of `--image-base=bad` and `--Xlink=/base:0x150000000` produce a valid link with LLVM. In both cases the COFF reader sees the valid base last. Validating each operand as it arrives misses the translation order. Give the translated switch and the forwarded spelling a shared destination, and let only another assignment to that destination replace its error.

File access needs the same care. Given `--symbol-ordering-file=missing --symbol-ordering-file=order`, ld.lld opens only `order`. Opening every file and discarding earlier errors can still leave superseded paths in the cache fingerprint. Keep the file request until the driver has resolved conflicts and checked whether sorting is enabled. An explicit symbol list can conflict with a graph even when the graph would otherwise be disabled.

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

## Running the surveys

The [edge survey](../scripts/verify-cli-edge-values.py) checks one valued spelling at a time. The exception for thread counts applies only to values above Bald's 4,096-worker limit. A rejected count of 1 or 4,096 still needs investigation. The [side output survey](../scripts/verify-cli-side-outputs.py) checks complete sets of files and compares the image bytes with the expected destination, including the special name `-`.

On Linux, use the repository's child subreaper for large surveys, particularly in containers where PID 1 does not reap exited children. Set `BALD_REFERENCE_GNU_LD` and `BALD_REFERENCE_MINGW_LD` to GNU ld 2.44 for ELF and MinGW respectively. Check the survey output for skipped reference tools.

```sh
cargo build --locked --profile ci-test -p bald
python3 scripts/test-subreaper.py python3 scripts/verify-cli-edge-values.py --linker target/ci-test/bald --jobs 1
python3 scripts/test-subreaper.py python3 scripts/verify-cli-side-outputs.py --linker target/ci-test/bald --mold mold
```
