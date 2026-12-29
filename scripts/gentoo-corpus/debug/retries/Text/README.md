# Text debug retries

Run from the Bald repository root with Bash, Python 3.12, PyArrow and Docker.
Keep the working directory private and outside Git. The public example is
`gentoo-debug/recovery-20261229-b/w001/part-01` at the revision below.
Use its build scripts and provenance, but the **root** packages.parquet for
release dependency evidence. The part's own table contains eleven other CPVs.

```bash
set -eu
t=$PWD/scripts/gentoo-corpus/debug/retries/Text
w=$(mktemp -d)
src=c177c31531f186333ab6e3cf74210fbf1e4e1ebb
git fetch origin codex/ready/corpus/Gentoo29Source
git show "$src:scripts/gentoo-corpus/debug/sources.py" > "$w/sources.py"
cd "$w"
rev=ccdc15369331c3f30017552b19ee2e2250848f6e
url=https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/resolve/$rev
curl -qfsSL "$url/packages.parquet" -o packages.parquet
cpvs=(app-editors/leafpad-0.8.18.1-r1 app-editors/zile-2.6.4 app-misc/gnuit-4.9.5-r2
      app-text/a2ps-4.15.7 app-text/cpdf-2.8.1 app-text/uudeview-0.5.20-r4)
python3 sources.py --cache cache --out staged "${cpvs[@]}"
python3 "$t/test_text_retry.py" packages.parquet staged
for cpv in "${cpvs[@]}"; do
    python3 "$t/text_retry.py" packages.parquet staged "$cpv" "plans/${cpv#*/}"
done
```

Source revision `d816a027f196fc4fa25e17e3fa50815deac0e394` is fixed by
sources.py. Stage all configurations, including Zile's test variant. The
generator selects just the release USE match. It pins the complete recipe
JSON, including patches and distfile hashes. No ebuild or source edits.
The queue helper at `a14816d104dd2402a1d739bdc18db1b2516d4039` is independent.
Use only the coordinator's claimed CPV and keep the queue outside this script.

## Coordinator image

Start with the part's verified base.tar filtered through build/filter.py.
Prepare a fresh local image with the verified Gentoo tree
`57dec8dc002a965c647f8d7acd4ffb459e7a31fc` at /var/db/repos/gentoo
and the part's build directory at /seed, including ld-capture.py and
collect.py from build/prepare.py. Leave /text absent. Install dependencies
before configure.sh installs the capture wrappers. The runner checks the
compile subset in plan.json against the VDB, reports USE drift and stops on
missing CPVs. This subset excludes runtime-only tools and is not a closure.
Use offline release dependency images or populate from a local cache.

To create the base image directly from the verified inputs in $w (the
part's build/ directory must include both Python helpers, no credentials,
and no unrelated files), use the following before running the example.

```bash
set -o pipefail
echo '856d1ed53415d68899494d9f240c66e08892ae1942998cd78337d65631590843  base.tar
a7a45c78c6961a6fd90fae0e8f034ba3a60c0baaafbdd5ddaf88cd9af6ab6ce0  tree.tgz
b1dbc26c24ffd8f6348fe1bb7ec96617b81b3ed56944912fda7e050a1970d92f  build/filter.py
ac1c5f2dad9465950607204cf31451ed28a09c71c94a3ec8ed239376d4ff7139  build/collect.py
cfff45c7fbd6406a2979b41e3e7947a31aa6a59b5c5632da4a81710b60702f80  build/ld-capture.py
17de6068b048797e8996bcba560f26866984bfd0513fe49a6577ee1b0e0c6d62  build/compile.sh
389ed4c2d5223bbc7ecd2a205ccd4aad78db23eb88008c315c3899ef4cbeab90  build/configure.sh
30e55b8f9265f1e0aa2eed974c5f679c5cb0aafe40bbe1ecf3819d67df206b9d  build/capture.sh' | sha256sum -c -
base=$(python3 build/filter.py base.tar | docker import -)
id=$(docker create --network none "$base" /bin/sleep 3600)
trap 'docker rm -f "$id" >/dev/null' EXIT
docker start "$id"
docker cp build "$id:/seed"
docker cp tree.tgz "$id:/tree.tgz"
docker exec "$id" bash -ec '
  mkdir -p /var/db/repos/gentoo
  tar xzf /tree.tgz -C /var/db/repos/gentoo --strip-components=1
  chmod -R a+rX /seed'
IMAGE=$(docker commit "$id")
docker rm -f "$id"
trap - EXIT
```

For example, with the coordinator's local image ID in IMAGE, still in $w:

```bash
bash "$t/run_text.sh" "$IMAGE" plans/gnuit-4.9.5-r2 gnuit-attempt
```

The script requires a full local sha256 image ID. It copies the plan into a
new container without host mounts or network and removes the container on
exit. Each successful run returns the raw /corpus (including effective.json,
records/links-bfd, installed snapshot under records, store and text-plan.json).
Keep build.log and exit with it. Require the usual DWARF, exclusion, licensing,
packaging and byte-identical replay checks before counting any recovery.

## Changes to the baseline

Release builds normally use -O2 -pipe. Both release linkers failed for
Gnuit and UUDeview, so their release flag fields are empty. Keep the part's
-O0 -g -pipe C/C++ settings, inherited LDFLAGS, BFD and clean compile.
Only target CFLAGS get the additional options below.

* Leafpad uses GTK 2, intltool and msgfmt. Restore the release Cairo X
  and FreeType harfbuzz settings when preparing dependencies. The ebuild
  enables printing and chooser and disables Emacs.
* Zile regenerates Vala with libgee, help2man and pkg-config ncurses.
  Preserve the release -Wno-incompatible-pointer-types for generated C.
* Gnuit uses the ebuild's AR patch, eautoreconf and --disable-transition.
* a2ps keeps nls and the Gentoo stdout patch, C locale and fresh configure
  cache. Require gettext, yacc, gperf, libpaper, wdiff and Boehm GC.
* cpdf uses native OCaml, exact matching CamlPDF and serial emake. Its
  Makefile sets CFLAGS to -fPIC and OCaml flags include -g. Portage flags
  alone cannot establish native object DWARF or C optimization level.
* UUDeview applies all eleven Gentoo patches and regenerates configure with
  Tcl and Tk disabled.

For both legacy C targets, apply the repository's portage-old-c options
`-std=gnu17 -fpermissive` via package.env for that exact CPV. Both archives
use declarations with empty parameter lists. C23 changed their meaning.
The release table records failed builds, not diagnostics proving their cause.
The mirrored full Manifests include AUX and EBUILD lines. All six Git
Manifests match just the DIST lines byte for byte. The generator checks the
full staging hashes and derives the Git checks from those lines.

## Preparing dependencies offline

For a fresh base image and a local release binpkg cache with transitive
dependencies, use the following **before** run_text.sh. Keep a separate
image for each target. BINPKGS points to the cache directory containing
Packages. This path needs trusted, compatible binaries, including compiler
tools. There is no online fallback.

```bash
cpv=app-editors/leafpad-0.8.18.1-r1
plan=plans/${cpv#*/}
id=$(docker create --network none "$IMAGE" /bin/sleep 7200)
trap 'docker rm -f "$id" >/dev/null' EXIT
docker start "$id"
docker exec "$id" mkdir -p /var/cache/binpkgs
docker cp "$BINPKGS/." "$id:/var/cache/binpkgs/"
docker cp "$plan/plan.json" "$id:/plan.json"
docker exec -i "$id" python3 - <<'PY'
import json, pathlib, subprocess
p = json.loads(pathlib.Path("/plan.json").read_text())
r = p["release"]
portage = pathlib.Path("/etc/portage")
(portage / "package.use/text-deps").write_text(r["package_use"])
(portage / "package.accept_keywords/text-deps").write_text(r["accept_keywords"])
with (portage / "make.conf").open("a") as f:
    print('FEATURES="-getbinpkg -buildpkg -news -pid-sandbox -network-sandbox -ipc-sandbox -mount-sandbox -xattr -parallel-fetch"', file=f)
missing = ["=" + dep for dep in p["dependencies"] if not pathlib.Path("/var/db/pkg", dep).is_dir()]
if missing:
    subprocess.run(["emerge", "--oneshot", "--usepkgonly", "--getbinpkg=n", *missing], check=True)
PY
dep_image=$(docker commit "$id")
docker rm -f "$id"
trap - EXIT
bash "$t/run_text.sh" "$dep_image" "$plan" "${cpv#*/}-attempt"
```

## Local evidence and limits

The clean base provided all checked dependencies for Gnuit and UUDeview.
Offline Docker captures succeeded with GCC 16 and BFD 2.47. GNU readelf
reported -O0 and -g in the direct package objects across gitfm, gitwhich,
gitkeys, gitwipe, gitview, gitps, uudeview, uuenview and minews. Ignore
configure probes when evaluating the raw 99 and 16 records. No application
tests or replay claims.

The base lacks Leafpad's intltool and GTK 2, and Zile's GLib, Vala and
libgee. The binpkg example needs a coordinator cache and was not exercised
here. For cpdf the local offline dependency order was dev-lang/ocaml-4.14.2,
dev-ml/findlib-1.9.6-r1, dev-ml/camlpdf-2.8.1. For a2ps it was
dev-libs/libatomic_ops-7.10.0, dev-libs/boehm-gc-8.2.12,
app-text/libpaper-2.1.3 and app-text/wdiff-1.2.2-r2. These were separate
disposable roots with dependencies installed from staged distfiles by
`emerge --nodeps --oneshot --usepkg=n --getbinpkg=n "=$dep"` in order.
Use the pinned tree's DIST hashes for findlib-1.9.6.tar.gz and gc-8.2.12.tar.gz,
absent as exact CPVs in the release source index. The a2ps trial omits the
Ghostscript and psutils runtime chain. This VM could not execute the
32-bit libatomic_ops configure probe. Inside that root only, put the
following in **both** /etc/portage/profile/package.use.force and
/etc/portage/package.use/corpus-gc before installing dependencies.
The first removes the profile force. This drops the release 32-bit ABI
for the two dependencies, preserving the target USE and source.

```text
dev-libs/libatomic_ops -abi_x86_32
dev-libs/boehm-gc -abi_x86_32
```
