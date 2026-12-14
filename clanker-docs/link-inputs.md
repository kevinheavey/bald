# Checking the Rust input sequence against the static certificate

An archive can supply several candidates for one symbol. The byte
sequence that reaches resolution matters even if every path named on the
command line is correct. The [input replay](../verification/LinkInputsReplay.lean)
compares every regular object and every lazy archive member in order,
including members that will never be extracted.

## Where the two sequences come from

The [Rust probe](../verification/link_inputs_probe.rs) runs as `ld.lld`
in each captured snapshot with the original warm arguments. It links the
Cargo artifacts from the same `bald-elf --no-default-features` build.
It calls `bald_response::Arguments::load`, checks that the fixture tokens
survive expansion unchanged, then invokes `bald_args::parse_link` with
the ELF frontend. It checks static incremental mode, the entry and output
name, and reports GC, the auxiliary file path and the numeric value of
`setting` from the parsed definitions or effective script assignments.

The probe passes those parsed arguments to
`bald_elf_driver_inputs::expand_inputs`. It checks that all ordinary
objects precede lazy members of a single optional archive. Their file
names and the archive owner must match the direct positional inputs.
It exports each expanded unit's actual bytes to a temporary directory.

Lean independently runs [LinkConfig](../verification/LinkConfig.lean)
and [Invocation.inputs](../verification/LinkInvocation.lean) on the
snapshot, including script evaluation and GNU archive decoding.
[exact_source](../verification/LinkInputs.lean) proves that an accepted
report has the command's input paths and yields exactly the same
`Inputs`, including both lists of byte arrays. The `certified` theorem
then transfers acceptance of a decoded attempt to a certificate for
the reported source, for any cache and observation.

## Results and limits

The default history matched 540 units across 109 commands. The triples
walk matched 2,785 units across 558 commands. Both include the two
revisions rejected at resolution. Ten negative controls change object
order, path order, object count, a single byte, the GC flag, archive
order, archive presence, script presence, a script value and an inline
definition. For each successful snapshot the [combined check](link-pipeline.md)
also requires the output, dependency notes and raw placement records
from that revision. Older snapshots without cache files need recapture.

This is a separate execution of the production parser and expander on
captured files. The probe uses an empty cache and no startup size hints.
It checks the fixture's direct paths and constant assignments. It does
not exercise library search, nested scripts, implicit dependencies, LTO
or arbitrary options. The proof assumes a faithful report. It does not
establish that every Rust path produces one.

With the Lean modules built, including `LinkSnapshot` and `LinkProduction`,
use the [history manifest](link-history.md#reproduction) and run

```sh
python3 verification/link_inputs.py "$work/links"
```

The combined `scripts/check-relr-proof.sh --images` run includes this check.
