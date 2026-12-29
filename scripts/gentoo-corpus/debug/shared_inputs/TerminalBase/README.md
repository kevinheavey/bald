# TerminalBase installed evidence

The requested pilot has **zero matching owners** in objects.parquet and
base-recipes.json. Its base tar and source index hashes match those of
recovery-20261229-b/w001/part-01 at the same revision. Only this sibling
provides the three example inputs, their case IDs and the two installed
recipes. Do not attach these inputs to the pilot. See evidence.json for the
two manifests, exact paths, links, hashes, notice provenance and gaps.

## Reproduce offline

Use Python 3.11+ with PyArrow 17+ (tested with 27). Populate a private ROOT
outside Git. Download from
https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/resolve/74401795299e7be1654b8dd0f72a8b41ab0f639e/
using the following relative paths.

* From gentoo-debug/recovery-20261230/w001/part-01 put SHA256SUMS,
  provenance.json, base-recipes.json and objects.parquet directly in ROOT.
* From gentoo-debug/recovery-20261229-b/w001/part-01 put those same four
  files plus invocations.parquet and notices/{MIT,ZLIB,ncurses-6.5-COPYING,zlib-1.4-LICENSE}.txt
  under ROOT/pool preserving paths. Follow this sibling's README.md to
  retrieve data/pack-00004.tar at its pinned release and decompress the
  single base.tar member. No filesystem extraction is needed.
* Put the [release source index](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus-sources/resolve/d816a027f196fc4fa25e17e3fa50815deac0e394/sources.parquet)
  directly in ROOT. Neither CPV has a row there. All 85 distfiles were
  available anonymously via the Gentoo URLs in the sibling recipes.
  From ROOT, after checking the sibling manifest, fetch only these files.

```sh
set -eu
echo '007cee97735b379933ba6a0880298b8872a81e5b8722f694b1a46fe5d8af035f  pool/SHA256SUMS' | sha256sum -c -
(cd pool && grep '  base-recipes.json$' SHA256SUMS | sha256sum -c -)
mkdir dist
python3 - <<'PY'
import json, subprocess
for row in json.load(open("pool/base-recipes.json")):
    if row["cpv"] in ("sys-libs/zlib-1.4", "sys-libs/ncurses-6.5_p20251220"):
        for a in row["archives"]:
            subprocess.run(["curl", "-qfsSL", a["url"], "-o", "dist/" + a["file"]], check=True)
PY
```

From this script directory, set ROOT and TAR to the absolute fixture
directory and uncompressed base.tar path. Use a fresh output path.

```sh
python3 terminal_base.py "$ROOT" "$TAR" "$ROOT/stage"
TERMINAL_BASE_ROOT="$ROOT" TERMINAL_BASE_TAR="$TAR" python3 test_terminal_base.py
```

Discard partial output on error. Without the variables only the fixture
test skips. The stage contains base-recipes.json (including build flags,
archive URLs, sizes and SHA-256), generic texts, upstream notices and
base-evidence.json matching evidence.json. For review_notices.py use only
the needed owners and corresponding files after independently establishing
capture ownership. No approval or target records are produced.

## Evidence limits

The saved environment confirms empty RESTRICT for zlib despite the absent
VDB file. For ncurses the saved value is test and VDB repeats that token.
Both use -O2 -pipe. Neither expression lists a separate exception. Generic
MIT and ZLIB templates have placeholders. Retain the attribution from the
actual upstream files for review. The patched ncurses COPYING includes
a name-use clause. Its differences match the 20250104 patch hunks.
Zlib LICENSE matches the source member directly. No full patch application,
binary rebuild, exhaustive per-file terms or exception review was performed.
