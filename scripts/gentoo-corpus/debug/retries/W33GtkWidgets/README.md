# GTK+ 3 debug retries (W33)

Run from the Bald root on amd64 Linux with Python 3.12, uv, curl, zstd, GNU
readelf and a local Docker daemon on /var/run/docker.sock. Give the cache a
single writer. Keep the workspace, logs and raw captures private and outside
Git. Allow several GiB for staging and Docker's temporary layers.

```bash
set -euo pipefail
r=$PWD/scripts/gentoo-corpus/debug/retries/W33GtkWidgets
w=$(mktemp -d)
echo "$w"
unset HF_TOKEN
export UV_CACHE_DIR="$w/uv-cache"
uv venv --python "$(command -v python3)" "$w/venv"
uv pip install --python "$w/venv/bin/python" --only-binary=:all: \
    pyarrow==27.0.0 zstandard==0.25.0 pyelftools==0.32
export PATH="$w/venv/bin:$PATH"
python3 -B "$r/test_w33_gtk_widgets.py"
python3 -B "$r/gtk_widgets.py" "$w/cache" --fetch
python3 -B "$r/gtk_widgets.py" "$w/cache" --stage "$w/plan"
bash "$r/run.sh" "$w/cache" "$w/run"
python3 -B "$r/test_w33_gtk_widgets.py" --run "$w/run"
python3 -B "$r/../../producer_gate.py" --captures "$w/run/recaptured" > "$w/producers.json"
```

The two uv commands prepare disposable Python tools. Only `--fetch`
downloads corpus inputs, using anonymous HTTPS. Staging is optional and
checks the cache without Docker and writes each job's inputs under `seeds/`.
The runner repeats staging and requires a new destination each time.
Append one or more exact CPVs to run.sh for a subset. For example, to
retry and inspect Kasumi alone, use

```bash
bash "$r/run.sh" "$w/cache" "$w/one" app-dicts/kasumi-2.7
tag=app-dicts__kasumi-2.7
python3 -B "$r/verify_widgets.py" "$w/one/recaptured/$tag" "$w/one/seeds/$tag"
```

## Inputs and failure diagnosis

* Use kheavey/gentoo-linker-corpus at
  `74401795299e7be1654b8dd0f72a8b41ab0f639e`. The root packages, runtime
  and objects indexes are pinned by debug/retry_plan.py. The pilot at
  `gentoo-debug/recovery-20261230/w001/part-01` supplies the filter,
  configure and compile scripts. Its checksums and provenance pin the base
  tar, Gentoo tree `57dec8dc002a965c647f8d7acd4ffb459e7a31fc`, linker
  and Bald capture helpers. Use debug/capture_archives.py for the wrapper
  that observes the exact target's compile-phase A.
* Use kheavey/gentoo-linker-corpus-sources at
  `d816a027f196fc4fa25e17e3fa50815deac0e394`. Select the exact release
  USE configuration with debug/sources.py. Compare the ebuild, patches,
  metadata and DIST lines to the pinned Gentoo tree. See `pins.json` for
  SHA-256 values for all five archives, four support archives and 34 GPKGs.
* A first offline Kasumi control using only its 28 runtime GPKGs failed
  in Meson at the GTK 2 fallback. GTK 3 was present. Its pkg-config
  lookup lacked xproto, kbproto, xextproto, renderproto and shared-mime-info.
  Use the pinned X.Org xorgproto 2025.1 archive from the ebuild URL and
  configure shared-mime-info 2.5.1 from source to get its real .pc file.
  The public target GPKG had MD5 `65fee9750c865a19dd6d8834e73b9eb0`,
  different from the required `ff50f79f4b14b8942529ca979dc5f673`.
* The five jobs share 27 runtime dependencies including GTK+ 3.24.52
  and GLib 2.88.4-r1. Keep the job-specific Anthy Unicode, Exiv2 and
  inih, libXres or lm-sensors packages. Get the X-enabled libglvnd 1.7.0
  and GObject Introspection 1.86.0-r1 builds from the runtime entries
  for kontrast 26.08.3 and file-roller 44.7. Require the same installed
  identity in the target and donor, without equal-USE substitutions.
  Verify the object range, decompressed SHA-256, BINPKGMD5 and internal
  GPKG category, version, slot, USE and build time.
* Directly unpacking the GPKGs worked for compilation but left the
  dependency owners out of Portage's installed database. The first
  `emerge --nodeps --usepkgonly` attempt for libwnck failed during GTK's
  postinst. Its immodules cache helper could not load libpangocairo-1.0.so.0.
  Merge the other pinned GPKGs first, then GTK. Keep the release package.use
  settings for FreeType (harfbuzz), libglvnd (X) and Cairo (X).
* GLib's source configuration supplies the archives for the split
  glib-utils and gobject-introspection-common ebuilds. Install the latter's
  build macros. Generate glib-mkenums and glib-genmarshal using the former's
  substitutions and Python 3.14, omitting manpages. Keep introspection on
  for both libraries. No target patch or flag override beyond the pinned
  debug configuration was needed.

## Offline results

The runner imports the filtered base locally. Each CPV gets a fresh
container with networking disabled, no mounts, a clean Docker client
configuration and no forwarded environment. Inputs and captures move by
`docker cp`. The runner removes each guest and its temporary image. Portage
uses profile default/linux/amd64/23.0 with GCC 16.2.1_p20260926, GNU ld
2.47 and `MAKEOPTS=-j4`. Target `ebuild clean compile` uses
`-O0 -g -pipe` for C and C++, retaining
`-Wl,-O1 -Wl,--as-needed -Wl,-z,pack-relative-relocs` for the linker.

| Exact CPV | Compile A | Primary output | GPKGs | Primary objects | All links / objects |
| --- | --- | --- | ---: | ---: | ---: |
| app-dicts/kasumi-2.7 | kasumi-unicode-2.7.tar.xz | kasumi | 30 | 10 | 1 / 10 |
| media-gfx/viewnior-1.8_p20210825 | viewnior-1.8_p20210825.tar.gz | viewnior | 31 | 17 | 1 / 17 |
| x11-libs/goocanvas-3.0.0 | goocanvas-3.0.0.tar.xz | libgoocanvas-3.0.so.9.3.2 | 29 | 19 | 2 / 20 |
| x11-libs/libwnck-43.3 | libwnck-43.3.tar.xz | libwnck-3.so.0.3.0 | 30 | 21 | 11 / 31 |
| x11-misc/xsensors-0.80 | xsensors-0.80.tar.gz | xsensors | 30 | 4 | 1 / 4 |

Counts exclude 30 configure probes. Both library builds generate temporary
introspection helpers. libwnck also links two tools and seven test programs.
The builds run their normal configure checks and code generators, including
the introspection scanner. No target is installed. No target application or
test program is run. All 82 direct objects have DWARF with literal
`-g` and final `-O0`. Kasumi uses C++14 and Viewnior uses C++20 alongside
C23. XSensors retains its upstream `-ansi` (C89).

Observed SHA-256 values for the primary outputs

```text
5cf667994ec84f5fb295b2d673419fa90a884b4404e2ba6d68518d2ffd97b61a  kasumi
b2b4b0b2ec211f76052c2732430bd0088fd4f4cc82a493ea6f76e59c11828f24  viewnior
6e2566e51eddfa3b8275f5ac032566c71fe8488a15c5ff87e0849d755ba83cbc  libgoocanvas-3.0.so.9.3.2
e8fda6f50925739b4d6ba2efc8271415fe767d67b3e89b1892ae89413c663b99  libwnck-3.so.0.3.0
d53c0652d49bbb8a6f5dd00d9fc0ae4110f137caad41b13ac3bbea96e3f02831  xsensors
```

See `run/logs`, `run/recaptured` and `run/evidence` by category__PF. A failed
build or rejected capture makes the batch exit nonzero. Keep the seeds with
the captures. The checker compares compile-phase A, Portage distfiles and
the guest archive hash. It verifies the installed binary identities against
`providers.json`, checks the shared library bytes and owners against the
GPKGs and inspects the captured link inputs with GNU readelf. An early
check rejected XSensors' /usr/lib64/libm.so.6. The base glibc 2.43-r7
records /lib64/libm.so.6, so the checker verifies the SHA-256 of the file
in the pinned base for this merged-usr alias.

Each `final.elf` is a non-executable copy of the primary linker output.
Require its SHA-256 to match the recorded link and its DWARF producers
to match the direct objects with multiplicities. The complete-run test
cross-checks the object evidence with pyelftools.

This is a compile subset. The four source-built support inputs are staged
outside Portage's installed database. The recorded output hashes describe
these builds. They do not establish reference replay. Runtime testing,
notice and license review, packing and publication remain separate.
