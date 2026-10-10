# Earlier bug fixes: performance audit, 2026-10-10

This closes the missing comparison for the 17 commits after `c866c6c7` through
`f9ff5433`. The later 95-test batch used `f9ff5433` as its baseline, so its
measurements did not cover these changes. The earlier archive/TLS measurements
also ended before this range. This audit does not cover every earlier commit
on 2026-10-10 and is not the canonical scorecard.

## Revisions and builds

The baseline is `c866c6c7603c5917604334fc0029caaf623acd25`; the candidate is
`f9ff54338ac9fd8947f0647c1fed8b29731db13f`. Both use the same toolchain and unchanged
`scripts/build-release.sh -p bald`. The baseline was rebuilt in a detached
worktree; the candidate is the release binary saved at `f9ff5433` before the
subsequent batch. Binary SHA-256 identities are recorded in both timing files
and the instruction-gate log. The current working tree's release binary was
preserved and restored; the two parser follow-ups below are the production
changes from this audit.

Commits covered:

- `d124eff9` Validate package metadata JSON grammar before linking
- `c6a583ff` Interpret glob metacharacters before comparing literal name bytes
- `ed93671b` Preserve literal option values across response-file boundaries
- `add39b5d` Validate version-script delimiters and preserve wildcard expression identity
- `4bb196b2` Include absolute Mach-O definitions in lazy archive extraction
- `ee1b8a29` Respect the option separator in prescans and response expansion
- `821aa9cd` Bound Mach-O command payloads to the declared load command table
- `48c9055a` Read modern dylib exports and validate command and trie boundaries
- `089ecf3f` Keep text stub architecture filters scoped and parse quoted lists and versions
- `a9fe6504` Bound PE DLL directories and section data to their declared regions
- `7435ee0d` Validate universal-file magic and index before selecting a slice
- `41e12429` Recognize definition-file comments without changing quoted names
- `9163ee1e` Reject unfinished script comments and separate adjacent words
- `5b13513f` Validate COFF archive references and recognize GNU 64-bit symbol indices
- `406fc283` Check WebAssembly memory limits against ordering and address width
- `0096ef33` Bound linker-script include recursion and restore sibling depth
- `f9ff5433` Stop NUL-terminated archive names before later GNU entries

## Instruction-count gate

The existing seven-workload gate passed with one Rayon worker and its 1.5%
threshold. This measures deterministic user-space instruction counts under
Callgrind, not elapsed time. The largest increase was 0.74% on `w6null`; the
remaining increases were at most 0.10%. See [instruction-gate.log](instruction-gate.log).

```sh
BALD_GATE_CANDIDATE=/tmp/bald-earlier-after scripts/perf-gate.sh /tmp/bald-earlier-before
```

## Changed-path instruction profiles

Profiles of all 17 synthetic workloads compare `c866c6c7` with `f9ff5433`.
They use cache off, one Rayon worker and explicit no-fork/one-thread flags
where supported (WASM is already in-process and receives neither flag).
Instruction deltas measure extra user-space work, not elapsed time. Four
profiles exposed increases above 1%; all other profiles increased by at most
0.13% or decreased. In particular, the small response-file timing signal was
not accompanied by comparable extra instructions.

| Workload | Instruction delta |
| --- | ---: |
| elf | +0.003% |
| elf-archive | -0.001% |
| elf-include | +0.007% |
| elf-metadata | +0.005% |
| elf-response | +0.004% |
| elf-version-script | +0.002% |
| macho | -0.161% |
| macho-archive | -0.021% |
| macho-dylib | +26.708% |
| macho-tbd | +33.988% |
| macho-universal | -0.085% |
| pe | -0.013% |
| pe-archive | +0.121% |
| pe-definition | -0.013% |
| pe-dll | +1.191% |
| pe-import-archive | +3.016% |
| wasm | +0.079% |

Raw counts: [focused-instructions.json](focused-instructions.json) and
[additional-instructions.json](additional-instructions.json). The additional
[profile driver](profile-remaining.py) and per-function annotations are kept.

## Paired wall-clock comparisons

All runs use warm inputs, cache off, ext4 outputs, identical preparation
before each arm, and matched fork modes. The timing boundary starts before
exec and drains descendants before the next sample. No measurements ran
alongside a compiler or another benchmark. Regular files actually opened by
both arms were traced and hashed; input identities were unchanged at the end.
Outputs match byte for byte, with determinism and output-inode checks for
application reuse cells. Intervals use Student-t bounds on paired log ratios;
values greater than one favor the candidate. Verdicts use a 1% margin.
Inconclusive results neither establish parity nor rule out small regressions.

### Native applications

Four real application links, each with fresh and reused disk-backed outputs,
64 balanced AB/BA pairs per cell, four threads and fork enabled in both arms.
The existing article harness verifies byte identity and per-arm determinism;
it does not execute these application binaries.

| Workload | Before/after | 95% interval | Verdict |
| --- | ---: | --- | --- |
| clang-release.ext4.fresh.t4.fork | 1.0039 | 0.9902–1.0177 | inconclusive |
| clang-release.ext4.reuse.t4.fork | 1.0027 | 0.9840–1.0219 | inconclusive |
| blender-release.ext4.fresh.t4.fork | 0.9997 | 0.9871–1.0124 | inconclusive |
| blender-release.ext4.reuse.t4.fork | 0.9998 | 0.9816–1.0184 | inconclusive |
| godot-debug.ext4.fresh.t4.fork | 1.0019 | 0.9957–1.0082 | parity |
| godot-debug.ext4.reuse.t4.fork | 1.0122 | 1.0017–1.0229 | inconclusive |
| blender-debug.ext4.fresh.t4.fork | 0.9992 | 0.9920–1.0064 | parity |
| blender-debug.ext4.reuse.t4.fork | 0.9967 | 0.9778–1.0161 | inconclusive |

Raw samples and command lines: [application-timings.json](application-timings.json).
Resolved file identities: [application-inputs.json](application-inputs.json).

### Changed-path synthetic workloads

Seventeen workloads exercise valid inputs through the changed readers and
scanners: 500-object ELF/WASM/Mach-O/PE links, version scripts, ELF archives,
package metadata, response files, script includes, binary dylibs, 4,500-symbol
text stubs, 500 universal objects, Mach-O archives, PE definitions, COFF archives,
short-import libraries and direct DLL inputs. The latter consumer links use
small objects against the larger dependency tables. There are four warmup pairs
and 120 balanced AB+BA rounds per workload, fresh outputs and default backend
thread/fork settings in both arms.

Native ELF outputs are loaded and `step0(7) == 507` is checked. WASM outputs
pass wasmparser. PE and Mach-O outputs are structurally checked by LLVM with
expected exports and PE imports; cross-target binaries are not executed.
Every timed pair has byte-identical output. Newly accepted inputs and behavior
that intentionally differs after a fix cannot satisfy that comparison and
are not represented as equivalent-output performance evidence.

| Workload | Before/after | 95% interval | Verdict |
| --- | ---: | --- | --- |
| elf | 0.9990 | 0.9862–1.0119 | inconclusive |
| wasm | 0.9914 | 0.9650–1.0186 | inconclusive |
| macho | 1.0061 | 0.9946–1.0178 | inconclusive |
| pe | 1.0208 | 0.9859–1.0570 | inconclusive |
| elf-version-script | 0.9990 | 0.9865–1.0118 | inconclusive |
| elf-archive | 0.9991 | 0.9880–1.0104 | inconclusive |
| elf-metadata | 1.0012 | 0.9882–1.0143 | inconclusive |
| elf-response | 0.9846 | 0.9727–0.9967 | inconclusive |
| elf-include | 0.9966 | 0.9848–1.0085 | inconclusive |
| macho-dylib | 0.9909 | 0.9780–1.0039 | inconclusive |
| macho-tbd | 0.9850 | 0.9731–0.9970 | inconclusive |
| macho-universal | 0.9941 | 0.9834–1.0049 | inconclusive |
| macho-archive | 0.9988 | 0.9895–1.0083 | inconclusive |
| pe-definition | 1.0115 | 0.9809–1.0431 | inconclusive |
| pe-archive | 0.9838 | 0.9529–1.0157 | inconclusive |
| pe-import-archive | 0.9784 | 0.9540–1.0035 | inconclusive |
| pe-dll | 0.9829 | 0.9590–1.0074 | inconclusive |

Raw samples and commands: [targeted-timings.json](targeted-timings.json).
Resolved file identities: [targeted-inputs.json](targeted-inputs.json).
The captured [corpus builder](corpus.py), [targeted harness](measure.py) and
[application driver](applications.py) retain paths from this host. Rerunning
requires the existing 500-object corpus, application corpus, pinned binaries
and the wasmparser validator described in the later batch's record.

## Text-stub regression found and fixed

The broad seven-row instruction gate did not cover Mach-O text stubs. A focused
4,500-symbol profile found that the quote-aware scanner added about 34% to the
whole link's instruction count. Its wall-clock comparison suggested about
1.5% slower links, but did not establish a regression exceeding the 1% margin.
The response-file profile added only 0.004% instructions, so that timing signal
was not supported by comparable extra instruction work.

Commit `490b4cbd` restores the ordinary unquoted list splitter and uses memchr
searches to skip non-delimiter bytes. Quoted/escaped scalars retain their state
machine. The next structural delimiter is cached across scalar delimiters so
long repeated-hash or quote runs do not rescan the suffix. Three tests cover
multiline lists, escaped/doubled quotes and long literal hash runs. All 22
parser tests and 79 Mach-O integration tests pass, as do Clippy, formatting,
crate-size and wildcard guards.

A second instruction profile compares the pre-batch baseline with `490b4cbd`,
which also contains the later 95-test batch: the text-stub workload executes
1.52% fewer instructions than the pre-batch baseline (about 26% fewer than the
original regressed candidate). Response-file instructions are 0.053% above
that baseline in this final binary. Profiles have fork disabled and one thread.
See [original focused counts](focused-instructions.json),
[fixed focused counts](focused-instructions-fixed.json), and their captured
[profile](profile.py)/[fixed profile](profile-fixed.py) drivers. Function-level
annotations are retained in the matching `*-instructions.txt` files.

The final wall-clock recheck uses 240 balanced AB+BA rounds in each of default
and no-fork/one-thread modes, against the pre-batch baseline. Outputs match byte
for byte and input hashes are unchanged. Both intervals remain inconclusive.

| Workload | Before/fixed | 95% interval | Verdict |
| --- | ---: | --- | --- |
| macho-tbd | 1.0082 | 0.9987–1.0177 | inconclusive |
| macho-tbd-no-fork | 0.9911 | 0.9797–1.0027 | inconclusive |

Raw fixed samples/commands: [fixed-tbd-timings.json](fixed-tbd-timings.json).
Resolved identities: [fixed-tbd-inputs.json](fixed-tbd-inputs.json).
The [fixed harness](measure-fixed-tbd.py) retains the measured commands.

## Binary-dylib and PE archive follow-up

The extra profiles found 26.71% more instructions for binary dylibs, 3.02% for
short-import archives and 1.19% for direct DLL inputs. Their original wall-time
intervals were inconclusive at the 1% margin. The PE costs had a shared cause:
filtering metadata out of the archive-member validation set lost the exact
iterator size hint, so collecting it repeatedly grew and rehashed the set.
The binary-dylib decoder allocated/copied a prefix for every queued trie node.

Commit `e86d774d` reserves the archive validation set up front and walks export
tries with one reusable prefix buffer and an explicit stack of parent cursors.
It preserves terminal, cycle, bounds and depth validation without recursion.
A checked one-byte ULEB fast path delegates longer encodings to the existing
checked decoder. A new branching-trie test verifies prefix restoration and
encoded depth-first export order; the deep-trie and malformed-terminal tests
continue to pass. All 33 tests across the two parser crates and 107 Mach-O/PE
integration tests pass, along with Clippy, formatting and both repository guards.

Final instruction rechecks against the pre-batch baseline use `e86d774d`, which
also contains the later 95-test batch:

| Workload | Original extra instructions | Final extra instructions |
| --- | ---: | ---: |
| macho-dylib | +26.708% | +0.932% |
| pe-import-archive | +3.016% | +0.800% |
| pe-dll | +1.191% | +0.361% |

These are measured instruction counts, not confidence bounds or a wall-time
parity claim. See [readers-fixed-instructions.json](readers-fixed-instructions.json)
and the captured [fixed profile driver](profile-readers-fixed.py).

The final binary's four reader timing rechecks have four warmup pairs and
120 balanced AB+BA rounds, default backend settings matched between arms, fresh
ext4 outputs and cache off. They compare against `c866c6c7`; outputs match byte
for byte and input identities remain unchanged. All intervals are inconclusive
at the 1% margin.

| Workload | Before/final | 95% interval | Verdict |
| --- | ---: | --- | --- |
| macho-dylib | 1.0020 | 0.9876–1.0166 | inconclusive |
| macho-tbd | 0.9926 | 0.9784–1.0070 | inconclusive |
| pe-import-archive | 1.0087 | 0.9866–1.0314 | inconclusive |
| pe-dll | 1.0069 | 0.9788–1.0359 | inconclusive |

Raw samples: [final-readers-timings.json](final-readers-timings.json).
Resolved inputs: [final-readers-inputs.json](final-readers-inputs.json).
Captured harness: [measure-final-readers.py](measure-final-readers.py).

The include and COFF archive fixtures needed corrections during preflight:
the include file initially replaced the default layout, and the archive's name
collided with another case's generated import-library sidecar. Both were fixed
before their timing loops. Retained earlier inputs were checked for unchanged
identities; the timing JSON documents those resumptions.

## Result

The text-stub and binary-dylib regressions were fixed and the PE archive
validation overhead was reduced. Both follow-ups are pushed.
No wall-clock comparison has a confirmed slowdown exceeding the 1% margin.
Inconclusive intervals remain a limit on the evidence; this is not an all-program parity claim.
