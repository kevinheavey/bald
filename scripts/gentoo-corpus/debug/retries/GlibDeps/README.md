# GlibDeps offline retries

Use Linux amd64, Python 3.12+, curl, zstd, GNU readelf and Docker. Run from
the repository root in a private scratch directory outside Git. The first
command with `--fetch` uses anonymous HTTPS. The runner rechecks the cache
offline before importing the filtered pilot base. Supply one or more exact
CPVs and a fresh output directory per run.

```bash
set -eu
r=$PWD/scripts/gentoo-corpus/debug/retries/GlibDeps
w=$(mktemp -d)
echo "$w"
jobs=(app-admin/analog-6.0.18 app-admin/clsync-0.4.5 app-admin/gkrellm-2.5.1
      app-text/libwpd-0.10.3 app-text/wv2-0.4.2-r4)
python3 -B "$r/stage.py" "$w" "${jobs[@]}" --fetch
bash "$r/run.sh" "$w" "$w/run" "${jobs[@]}"
```

For a plan only, use `--stage "$w/plan"` instead of `--fetch` after caching.
Each build gets a fresh container, an empty Docker client configuration,
no network and no host mounts. Portage installs only the selected GPKGs
on top of the base, with dependency resolution disabled. This is a compile
subset, not a runtime installation. The pinned pilot runs
`ebuild clean compile` under the amd64 23.0 profile with GCC 16, GNU ld.bfd
2.47 and `-O0 -g -pipe`. Only wv2 receives a local patch, described below.

## Input evidence

Use the root tables at kheavey/gentoo-linker-corpus revision
`74401795299e7be1654b8dd0f72a8b41ab0f639e`. The pilot
`gentoo-debug/recovery-20261230/w001/part-01` supplies the build scripts
and provenance. Its SHA256SUMS pins the tree archive hash through provenance.
The checkout supplies collect.py and ld-capture.py checked against those
pins. The base and dependency objects are zstd ranges from objects.parquet.
Match packages.parquet dependency CPV and USE to runtime.parquet across
all packages, then verify the uncompressed SHA-256 and BINPKGMD5. This
also covers build-only Boost and wv2, which lacks a successful runtime row.
The three GLib consumers reuse one verified glib-2.88.4-r1 download.

To reproduce the release joins and negative controls, install PyArrow
and run after fetching. The source helper verifies the source release
`d816a027f196fc4fa25e17e3fa50815deac0e394`.

```bash
url=https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/resolve/74401795299e7be1654b8dd0f72a8b41ab0f639e
for name in packages runtime objects; do
    curl -qfsSL "$url/$name.parquet" -o "$w/$name.parquet"
done
python3 -B "$r/../../sources.py" --cache "$w/cache" --out "$w/stage" "${jobs[@]}"
python3 -B "$r/test_glibdeps.py" "$w"
```

## Capture checks

Keep all of `$w` private. For each successful compile, inspect
`run/results/$cpv/{build.log,corpus,evidence.json}`. Rerun the evidence
check with `python3 -B "$r/verify.py" "$w/run/results/$cpv/corpus" "$cpv"`.
The checker compares A, USE, debug and linker flags, installed binary hashes
and build status. It reuses check_capture.py to exclude probes, verify
stored inputs and inspect DWARF producers of direct objects. The report
records output hashes and per-object evidence. A successful check does
not establish byte-identical replay, licensing clearance or publishability.


## Offline build observations

The first four builds below use the original tree and distfiles. Hashes
are observed GNU ld output SHA-256 prefixes. The object counts cover
direct objects with verified contents and compilation-unit producers.
The release joins and synthetic rejection tests above are separate.

| CPV | A | Output and SHA-256 prefix | Objects |
| --- | --- | --- | ---: |
| app-admin/analog-6.0.18 | analog-6.0.18.tar.gz | analog b9ad00f57abc | 28 |
| app-admin/clsync-0.4.5 | clsync-0.4.5.tar.gz | clsync c89edac00faf | 13 |
| app-admin/gkrellm-2.5.1 | gkrellm-2.5.1.tar.bz2 | gkrellmd 3f69cd4d4cb3 | 7 |
| app-text/libwpd-0.10.3 | libwpd-0.10.3.tar.xz | libwpd-0.10.so.10.0.3 d295aa15ed9f, wpd2raw 3f9b23b2f68f, wpd2html 485e1bfa6404, wpd2text 6cc36e4c4d58 | 173 |
| app-text/wv2-0.4.2-r4 (patched) | wv2-0.4.2.tar.bz2 | libwv2.so.4.0.1 8314289e4765 | 36 |

The clsync build runs gencompilerflags to create compilerflags.h.
Its compile command omits CFLAGS and the helper lacks DWARF. The report
explicitly excludes this build tool. A gate that scans the entire raw
directory without that exclusion will fail. GKrellM builds only the
server under the release USE selection.

Unmodified app-text/wv2-0.4.2-r4 found GLib and libgsf but failed at
cmake/MacroCreateLibtoolFile.cmake:12 because CMake 4 disallows reading
LOCATION. The retry stages wv2-cmake4.patch as a Portage user patch
only for that CPV. It removes the call generating the .la file which
the ebuild deletes at install time. The library target, dependencies
and ebuild's C++11 setting remain unchanged.
The patched retry compiled successfully. Its effective CXXFLAGS are
`-O0 -g -pipe -std=c++11`. The local check requires this exact sequence
for wv2. The generic replay checker does not allow the language standard
in its compiler flag list. No reference replay was attempted here.
