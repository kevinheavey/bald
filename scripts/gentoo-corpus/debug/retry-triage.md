# Offline Gentoo debug retry triage

Pass one attempt per local regular file, in a known order. Keep the ordered
CPVs and attempt IDs with the private logs. Use Python 3.11+ on Linux.

```sh
python3 scripts/gentoo-corpus/debug/retry_triage.py -- first/build.log second.log
python3 scripts/gentoo-corpus/debug/retry_triage.py --exit-code 124 -- slow/build.log
python3 -B scripts/gentoo-corpus/debug/test_retry_triage.py
```

The program reads only the named files, refuses final symlinks, never runs
commands and writes JSON to stdout. Keep redirected output private. The
default excludes paths, excerpts and arbitrary matched names. `--details`
adds a lowercased dependency token which can disclose private information.
Invalid inputs stop the batch with exit 2. Exit 0 means classification ran.

Join `version: 1` results by one-based `input`. Each has a category, phase,
rule, one-based diagnostic line (null without a line), count of suppressed
probe lines and a suggested next_step. A missing_dependency can have a null
provider_hint. Verify headers, tools, pkg-config search paths, USE and exact
BDEPEND/DEPEND against the pinned recipe before changing the build root.
Check possible_c23 with a package-local C-only -std=gnu17 comparison while
retaining the debug flags. Ordinary prototype bugs can look identical.

Supply only the outer attempt exit code. Zero takes precedence and 124
indicates timeout. The pilot's /corpus/status covers compilation only.
Collection may still fail. Without explicit status, timeout evidence wins,
followed by missing dependencies, likely C23, configure errors, capture
errors and generic build errors. A trailing capture.sh failure alone is a
fallback since that wrapper also runs the build. Inspect the original log
for multiple failures. Configure checks can emit errors during success.
Conftest and CMake scratch diagnostics are suppressed. Optional dependency
messages are held until a configure failure or discarded on compile entry.
An unrelated optional check can still be blamed if configure later fails.
Truncated, interleaved and localized logs can lose context. Neither
probe_only nor unknown certifies success. No queue or capture is modified.

The offline suite uses synthetic attempts and the eight recorded LegacyC
diagnostics. The public pilot gentoo-debug/recovery-20261230/w001/part-01
at 74401795299e7be1654b8dd0f72a8b41ab0f639e has successful fetchlog and
genromfs entries and supplies no failed build logs. Use source revision
d816a027f196fc4fa25e17e3fa50815deac0e394 for recipe review.
