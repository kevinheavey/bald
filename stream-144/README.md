What waits here is described in `clanker-docs/lean-linker-roadmap.md`, "The order for GNU `ld`" of stream 144.

`translation.diff` corrects what `scripts/check-crates-aeneas.py --format pe --clean-only --keep DIR ~/aeneas pe-extract-scan` writes to
`DIR/pe/checked/pe-extract-scan/clean/PeExtractScan.lean`, so that the `PeScan*` modules compile: `add_roots` also returns its iterator.
The Rust here is from before `retry` had the set of the members that were read as a third argument.
