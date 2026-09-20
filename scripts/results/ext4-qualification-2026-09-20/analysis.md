# Remaining inconclusive comparisons

Independent 30-pair confirmation establishes a Bald win over Mold on htop
full-LTO, but iotop and Redis full-LTO remain inconclusive. There are no
confirmed losses and no inconclusive Wild comparisons.

Three subsequent `--stats` diagnostic runs per remaining case used the same
frozen Bald binary, captured arguments, and ext4 output filesystem:

| Project | Time in LTO phase | Time outside LTO phase |
|---|---:|---:|
| iotop | 98.92–98.94% | 13.0–13.2 ms |
| Redis | 98.54–98.82% | 37.6–41.9 ms |

These cases are overwhelmingly dominated by the compiler backend. The
outside-LTO figures also include process and instrumentation overhead; they
are not pure native-linker measurements. The end-to-end confidence intervals
still include parity, so neither case counts as a win. They provide little
resolution for further native-linker optimization, and do not justify another
large tuning campaign. This does not imply the entire LTO integration is
unoptimizable or that Bald and Mold have identical linker-core performance.

The profiles are diagnostics only and do not enter timing verdicts or
averages. Reproduce with `profile-inconclusive.py`; raw diagnostics are in
`final-lto-profiles.json`. All 133 comparable non-LTO cases beat both rivals.
