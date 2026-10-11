# Weak visibility through Mach-O partial links

A private weak definition followed by a public weak copy exported its name
in a direct dylib link, but disappeared from the exports after linking
through `-r`. Conversely, an automatically hidden weak definition followed
by a private weak copy became public after `-r`. Both changed ABI visibility
depending on how a build grouped its objects.

Fix `d5fec9f18254ac7abc4b31b02359c07f40f86689` merges weak visibility
using the same rule as the final linker: every copy must be private extern
or automatically hidden for the winner to stay hidden. Otherwise the winner
loses both hiding flags. All-hidden merges keep the winner's flag form, and
strong definitions retain their own visibility. The existing merge boolean
is reused; no new table, allocation or pass is added. Linker-script support
is untouched.

The new regression fails on the baseline release and passes on the fixed
release. It covers private/public/automatically hidden weak copies, strong
overrides, both input orders, and one/two partial stages. The selected
relocatable, core and ld64-option suites report 81 passing integration tests.
Native runtime tests return early without a macOS SDK. Clippy passes for the
affected crate, all targets, with warnings denied. Formatting, crate size
(612 first-party crates), wildcard-import and whitespace guards pass.

`reproduce.py` checks 112 partial-to-final combinations, covering both
arm64 and x86_64, seven visibility pairs, both orders, two stages and two
binaries. All 56 candidate checks pass. The baseline fails eight checks,
split between the lost public export and newly exposed hidden definition.
All 28 direct LLVM ld64.lld controls agree with the visibility model. LLVM
does not implement Mach-O `-r`; staged checks use raw symbol flags and exports
against the direct-link model. Strong overrides also retain their binding.

The baseline is `2ee404f23a5cffdb36bc4b8573f1b0caa76943f2`, with the
same source as its saved canonical release built at `acf59ecf`. Both arms use
`scripts/build-release.sh -p bald`. Binary/input hashes, commands, versions,
pair orders, output hashes, instruction totals and native timing samples are
retained in `measurements.raw.json.gz`; `measurements.json` omits only samples
and pair orders. `validation.tar.gz` contains generated fixtures, logs and the
last Callgrind profile for each arm; all three profile totals are in the report.

Six benchmark workloads use outputs that are correct and byte-identical in
both arms. They cover ordinary final/partial links, 1/256/4,096 public weak
definitions, and 64 mixed pairs with the public copy first. Partial outputs
have the modeled weak count and flags; relinking them has the modeled exports.
Incorrect baseline outputs are checked separately and are never timed as
valid outputs.

Compilation, correctness checks and three Callgrind profiles per arm precede
native timing. Each workload uses fixed 3,000 balanced AB/BA pairs, warm inputs,
fresh outputs, cache disabled, one worker and `--no-fork`. Every invocation
drains children and checks its output hash. A 1% latency margin uses Holm
correction at suite alpha 0.025. An inconclusive result permits a fresh fixed
4,000-pair follow-up at alpha 0.025, without pooling or early stopping.
All six comparisons clear the margin without a follow-up.

| Workload | Latency change | Instruction change |
| --- | ---: | ---: |
| Ordinary final | +0.016% | +0.003% |
| Ordinary partial | -0.133% | -0.0001% |
| Public weak, 1 | +0.086% | +0.001% |
| Public weak, 256 | +0.225% | +0.098% |
| Public weak, 4,096 | +0.342% | +0.209% |
| Mixed, 64, public first | -0.254% | +0.056% |

Two 120-second ELF semantic audits were clean: 1,846 COMDAT cases and 1,757
symbol-resolution/archive-extraction cases, seed 2026101106. Both use an
independent model, GNU ld, execution and GNU/Bald producer-consumer combinations
through partial links. Their logs are archived. They ran on the baseline before
this Mach-O-only change.

Reproduce with matched releases from the named revisions:

```sh
python3 scripts/results/macho-weak-visibility-2026-10-11/reproduce.py /path/to/baseline/bald /path/to/candidate/bald --baseline-revision 2ee404f23a5cffdb36bc4b8573f1b0caa76943f2 --candidate-revision d5fec9f18254ac7abc4b31b02359c07f40f86689 --output /tmp/measurements.raw.json
CARGO_TARGET_DIR=/tmp/bald-tests cargo test -p bald --test macho_relocatable --test macho_core --test macho_ld64_options
```

These are local Linux arm64 Mach-O cross-link measurements. Native macOS
execution was unavailable; the results do not establish latency for every
host or workload. Staged visibility checks ran for both architectures.

Main advanced to `059f9322` with an ARM build-ID hashing acceleration before
the evidence push. Merge `ddb137c232bc343dca3c4900f0ada16b08f703e3` changes
no Mach-O source relative to the measured fix. The ARM implementation is
compiled out on this x86_64 host. Its canonical release passes all 81 selected
integration checks and affected-crate clippy. `check-merged.py` confirms exact
byte equality for all 56 candidate partial/final pairs and six benchmark
outputs; see `merged-validation.json`. Timings remain attributed to
`d5fec9f1`; the merged update was not retimed.
