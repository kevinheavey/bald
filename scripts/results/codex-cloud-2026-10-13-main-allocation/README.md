# Main allocation isolation

Baseline: current main 76e239391. Candidate: 3c4117f78, just dropless same-layout
indexed-result collection reuse and wide ordinary output reservation. No ordinal
header change, no rejected packing order or forced-inline prototypes. Both use
ordinary release builds, same PIE and ThinLTO settings/toolchains.

The preceding independent ordinal comparison qualified a wide-case gain but
left the dense archive inconclusive; see the ordinal-allocation experiment branch
0a11f353b. It does not establish this current-main source contrast.

Plans fixed before measurement: independent 48-preparation qualification with
27,648 links, and an 18-preparation full corpus study with 20,736 links across
16 workloads at one/four workers, including relative-path cases. Four and 64
simultaneous source/control contrasts, respectively. Worst same-source confidence
interval bias corrects source bounds; gain/loss requires a 1% practical margin.
Inconclusive does not establish equivalence/noninferiority. Technical interference
excludes whole cohort; no valid statistical retry, pooling or sample trimming.

Space-constrained storage uses verified lossless gzip archives. All primaries
expand to independent ordinary files on the same tmpfs before timing. Each
source's buddy is hardlinked identically across its arms. Decompression and
verification are outside link clocks but inside whole-campaign quota guards.
Generated release cache executables are reclaimed only after archive SHA checks.
The benchmark source code, build modes and linker outputs are unchanged by this
archival operation.

Results and functionality checks will be appended when complete.
