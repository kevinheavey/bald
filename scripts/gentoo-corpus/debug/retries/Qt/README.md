# Qt 6 debug retry

Run from the Bald root on Linux amd64 with Python 3.12, PyArrow, curl,
zstd, GNU readelf and a disposable Docker daemon. Keep the cache private
to one writer and all output outside Git.

```bash
set -euo pipefail
qt=scripts/gentoo-corpus/debug/retries/Qt
work=$(mktemp -d)
python3 -B "$qt/test_qt_retry.py"
python3 -B "$qt/retry_qt.py" "$work/cache" --fetch
bash "$qt/run.sh" "$work/cache" "$work/run"
QT_RETRY_RUN="$work/run" python3 -B "$qt/test_qt_retry.py"
```

Append either exact CPV to run.sh for a single retry. Use a fresh output
directory. Only --fetch needs public network access. It downloads the
pilot helpers, base, tree, release indexes, binary packages and source
inputs. The offline stage repeats integrity checks. Run
`python3 -B "$qt/retry_qt.py" "$work/cache" --stage "$work/plan"`
to inspect the plan without Docker.

The release is kheavey/gentoo-linker-corpus at
74401795299e7be1654b8dd0f72a8b41ab0f639e. The checksum list for
gentoo-debug/recovery-20261230/w001/part-01 pins the capture scripts
and provenance, including the base and Gentoo tree. The shared sources.py
verifies kheavey/gentoo-linker-corpus-sources at
d816a027f196fc4fa25e17e3fa50815deac0e394. The tree's thin Manifest must
match the DIST lines of the source Manifest. Neither ebuild is modified.

Each retry.json joins runtime.parquet dependencies to objects.parquet
ranges and the exact target's packages.parquet installed records. Require
matching enabled USE and BINPKGMD5, including QtBase 6.11.3-r2 with GUI
and widgets. Its binary supplies qmake6 and moc. svn2git also uses
Qt5Compat 6.11.3, Subversion 1.14.5-r3 and APR 1.7.6-r1.
This is a compile retry using selected binary providers. It skips dependency
resolution, target installation, application startup and runtime tests.

Each guest starts from the filtered base with networking disabled, no host
binds and no credentials passed. The pilot runs ebuild clean compile and
records A during compile. Keep the seed retry.json and recaptured directory
together. qt-evidence.json identifies one expected final GNU ld output,
lists exclusions and checks its SHA-256 and DWARF producers against all
direct objects. Only raw captures are produced. Replay, notices, packing
and publication remain separate.

## Observed raw captures

On amd64 with Gentoo GCC 16.2.1 20260926 and GNU ld 2.47, both builds
returned zero. Each recorded one final link and zero probes. Every final
GNU C++20 producer contained `-g -O0` and matched the direct objects.
The SHA-256 values identify this run. They do not promise deterministic
rebuilds or establish replay.

| CPV | Providers | Compile A | Output | Units | .debug_info bytes |
| --- | ---: | --- | --- | ---: | ---: |
| dev-vcs/svn2git-1.0.20 | 38 | svn2git-1.0.20.tar.gz | svn-all-fast-export | 5 | 1935743 |
| media-gfx/clockphoto-1.2-r1 | 31 | clockphoto-1.2.tar.xz | clockphoto | 3 | 886108 |

```text
8b0f0143fdc05aedfa2d714cc16b35f3e8519cbb0656f03374692f27b6d42d02  svn-all-fast-export
aad8e4e78fea622622791060100102e6922625c0f52cbcc5a517b0cce64e1131  clockphoto
```
