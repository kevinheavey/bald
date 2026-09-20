# ThinLTO cache reuse and layout guard fixes

The two failures documented in the preceding benchmark commit were reproduced
on its unchanged parent and are addressed here.

## ThinLTO

The adapter's additional cache namespace included worker count. Changing
`--threads=1` to `--threads=4` consequently selected another directory and
recompiled modules whose LLVM per-module keys were unchanged. Remove worker
count from this namespace. Continue to distinguish helper/runtime identities,
optimization settings, relocation model, full-LTO partitions and LLVM arguments.
LLVM still keys individual objects by their inputs and symbol resolutions.

The namespace regression check now covers automatic, 1-, 4- and 32-worker
requests and ensures partition changes remain distinct. The existing Windows
integration test exercises real cache files, unchanged modification times,
byte-identical outputs, edited inputs, mixed full/ThinLTO, debug output and
execution. All 27 Windows options/debug tests pass.

The cache namespace changes once after this fix; existing entries may stay on
disk but are not reused under the old namespace. Subsequent worker-count changes
reuse the new namespace normally.

## Layout guard

The flat-layout baseline omitted `branch_routes` and `x86_jump_flips`, added by
earlier branch optimizations. On this host those maps contribute 32 bytes each,
explaining the measured 2,144 bytes versus the old 2,080-byte ceiling. Add the
sizes of those exact field types to the baseline; retain the two-word limit on
grouping overhead. No production layout or allocation changes.

## Final validation

- Standard `scripts/test-all.sh` passes with no test filters: 1,549 reported
  passes, zero failures, three ignored tests. Its census records 88 platform
  skip messages, so this does not claim every platform runtime was exercised.
- Workspace Clippy with warnings denied, formatting, source-key validation,
  all 357 crate-size checks and the 10 MiB Git file-size guard pass.
- Source-matched PGO retraining passes the maintained instruction gate:
  worst row +1.276463%, below its +1.5% ceiling. This is an instruction-count
  acceptance check, not a new full-corpus wall-time comparison against rivals.
- Profile archive round-trips exactly. Build-time instrumentation is excluded
  from the new training profile by the previously corrected training script.

Logs and the final binary/profile/source identities are recorded here. The
previous failure records remain historical evidence; both failures are now fixed.
