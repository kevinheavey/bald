# Shared LZ4 and Zstandard notice evidence

Run from the checkout root with Bash, curl, zstd, Python 3.11+ and PyArrow
(tested with 27.0.0). Allow 4 GB of scratch space outside Git. The download
uses anonymous HTTPS. Extraction and tests run offline against a trusted,
immutable cache. Discard partial outputs after a failure.

```sh
worker=scripts/gentoo-corpus/debug/shared_inputs/Compress
work=$(mktemp -d)
bash "$worker/fetch.sh" "$work/cache"
python3 -B "$worker/extract.py" "$work/cache" "$work/draft"
COMPRESS_CACHE="$work/cache" python3 -B "$worker/test_compress.py"
```

The SHA256SUMS pin for gentoo-debug/recovery-20261230/w001/part-01 at
kheavey/gentoo-linker-corpus@74401795299e7be1654b8dd0f72a8b41ab0f639e
authenticates provenance.json. Its release hashes identify the root indexes
and kheavey/gentoo-linker-corpus-sources@d816a027f196fc4fa25e17e3fa50815deac0e394.
The pilot supplies provenance. Counts below are input occurrences across
the root invocations index, restricted to these owners and shared=true in
objects.parquet. Neither library is claimed as an input of the pilot cases.

| Owner | Installed file | Spellings | Occurrences | SHA-256 |
| --- | --- | ---: | ---: | --- |
| app-arch/lz4-1.11.1 | /usr/lib64/liblz4.so.1.11.1 | 3 | 1521 | 8ddf658b86caf00eae6f405e88d15d4e72e6861bad0a00b0b1ffb8ad093c5f34 |
| app-arch/zstd-1.6.0 | /usr/lib64/libzstd.so.1.6.0 | 7 | 4121 | e0e25caa2728da888656ffca9defe92ff2a1431a13ed769e86cd182f6a8473a7 |

Both chains run from .so through .so.1 to the versioned file. The 32-bit
Zstd digest c0ba2bd5fc85763b6dacb25571b3a737729cca66bcc2b638966247468c906ab5
has shared=false and is excluded. See evidence.json inputs for raw path
counts, container and object ranges, symlinks and source tree hashes.
Zstd matches the base tar and VDB CONTENTS. LZ4 matches the image and
metadata of the runtime dependency GPKG. Its recipe location describes
that archive. It cannot serve as a base VDB location for pack.py or
review_metadata.py. Establish the dependency installation independently.

## Private review

For [review_notices.py](../../review-notices.md) use draft as --sources,
draft/base-recipes.json as --base-recipes and a private copy of
draft/evidence.json as --evidence. Merge the actual target owners and
reviewed packages from the selected captures, adding other required owners,
recipes and files and retaining only used entries. Match raw paths, hashes
and installed provenance independently for each capture. Supply --recipes,
--captures and a fresh --out as usual. Omit --public-part because the
reviewer pins an older pilot. The test exercises the installed side with
an intentionally incomplete target.

Both installed RESTRICT values are test. Preserve LZ4's BSD-2 GPL-2
expression and review the lib/ split and GPL version language in LICENSE.
Preserve Zstd's `|| ( BSD GPL-2 )`, including its specific BSD wording.
Review the bundled divsufsort permission grant and the other notices
identified in owners.exceptions. No separate linking exception is assumed.
The generated library notice files group identical copyright comment blocks
from lib/ C, header and .S files by source path, including legacy sources.
This can include unused code and miss other forms of attribution. Verify
applicability, completeness, configuration, patches and corresponding source
obligations separately. No rebuild, signature validation or clearance.
