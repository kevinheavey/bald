# Checking archive pulls from production reports

The [native runner](../verification/link_discovery.py) invokes the production
ELF linker in LLD mode with `--trace` and `--why-extract=why`. The
[report writer](../crates/bald-elf-reports/src/lib.rs) obtains the live
files and the reason for each archive pull from the extraction result.
The checker sees both reports, the regular objects, the actual indexed
archive and the resulting executable.

## What Lean checks

[LinkDiscovery](../verification/LinkDiscovery.lean) recovers the ordered
members and labels from the [GNU archive reader](../verification/LinkAr.lean).
It rejects ambiguous object identities or labels. The native runner supplies
no selected subset, symbol keys, pull order or layout.

The trace must list every live input in file order. The reasons have a
different order from the demands in some links. For instance, if the last
member calls the first, the report can list the first member before its
referrer. `accept_sound` checks a permutation of the complete reason list,
including multiplicity. `Justifies` gives the corresponding ordered proof.

* Each step identifies the first eligible reference across the current
  files, its first referring file and the first remaining provider in the
  index. The reported symbol, referrer and archive member must match.
* The proof adds that member to the live list and removes it from the pool.
  It can stop only once all serviceable strong requests are satisfied.
* `Justifies.count` accounts for every newly live member. The number of
  pulls equals the number of reported reasons.

[Replay](../verification/LinkDiscoveryReplay.lean) checks the traced
executable's fields and literal bytes at their actual placements.
For the five archive revisions from the [static history](link-history.md)
it also checks the original incremental executable against the same job.
`LinkDiscovery.Image` proves agreement of observations even if the two
layouts differ. A control substitutes another revision with the same
winning member and different instructions.

## Coverage and limits

The run checks 31 reports with 65 pulls. It includes all 24 orders of four
archive members with weak and strong competitors for one name, two paths
through a cycle and backward references. Another member satisfies two
pending demands in one pull. A lone undefined weak reference in a
nonallocated section leaves the archive untouched. Seven report controls
change live files, omit or duplicate an event, or change the referrer,
provider or symbol.

The extra diagnostic runs disable caching. They test production selection
on these inputs. The proofs apply to accepted reports and images. They
do not establish how every Rust queue or speculative path behaves, or
recover the original incremental process's internal event order. The
subset uses distinct simple filenames, one short-name GNU archive,
ordinary symbols, no synthetic assignments and direct output placements.

Run `scripts/check-relr-proof.sh --images` on Linux x86-64. To check an
existing history with the Lean modules built on `LEAN_PATH`, use

```sh
python3 verification/link_discovery.py --linker target/debug/bald-elf "$work/links"
```
