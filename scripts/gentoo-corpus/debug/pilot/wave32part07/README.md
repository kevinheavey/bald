# Private target notices for wave 32 part 07

From the checkout root with curl and uv, use fresh private scratch space.

```sh
p=scripts/gentoo-corpus/debug/pilot/wave32part07
work=$(mktemp -d)
uv run --with pyarrow python -B "$p/extract07.py" --fetch "$work/cache" "$work/review"
ATTR07_CACHE="$work/cache" uv run --with pyarrow python -B "$p/test_wave32part07.py" -v
```

Omit --fetch for offline reuse with a new destination. sources.py verifies
kheavey/gentoo-linker-corpus-sources at d816a027f196fc4fa25e17e3fa50815deac0e394,
including both indexes, tree and archive hashes. Pilot 2 helpers check
Manifest EBUILD and DIST sizes, BLAKE2B and SHA512. The literal ebuild
LICENSE must match the archive row. Generic GPL-2, GPL-3 and LGPL-2.1 come
from kheavey/gentoo-linker-corpus at 74401795299e7be1654b8dd0f72a8b41ab0f639e,
gentoo-debug/recovery-20261230/w001/part-01. Other texts come from the
source snapshot's gentoo/licenses. Extra texts are candidates for review.

targets.json selects whole regular members (null) or inclusive one-based
line ranges. For other CODE suffixes the scanner takes matching block and
line comments, including generated parser exceptions. Each inventory pin
is SHA-256 of the sorted-key Python JSON encoding of the members map in
archives.json. Each member has a full SHA-256 and zero or more original
byte ranges [start, exclusive end, excerpt SHA-256]. Empty ranges flag gaps.
Keep this map with the private draft since the reviewer prints basenames.
Regex matching can retain unrelated comments and miss split notices, strings,
generated inputs and terms outside the scanned files. Check contact details,
build helpers, documentation and patches separately.

| Target | Empty ranges | Review against actual inputs |
| --- | ---: | --- |
| PostgreSQL | 406 | Includes contrib/btree_gin/btree_gin.c. Compare 2026 COPYRIGHT with 2025 psql banner. Trace GPL-2, readline, optional JIT LLVM exceptions, PL/Perl, Ryu, regex and port code. |
| Mailfilter | 0 | GPLv3 COPYING vs v2+ headers. Check README and socket.cc OpenSSL exemption, Bison output, optional LGPL getopt and RSA MD5 derivative identification after the prototypes patch. |
| inadyn | 3 | src/mbedtls.c, mbedtls_base64.c and mbedtls_hash.c. Verify TLS selection and bundled compatibility code. README discusses OpenSSL without an explicit grant. |
| libasyncns | 0 | LGPL 2.1 or later wording, resolver patches and library relinking. |
| libosmo-dsp | 0 | GPL v2 or later headers, packaging credits and FFTW linkage. |
| relay-ctrl | 11 | All scanned code relies on package context. Check README coverage, chdir patch and bglibs. |
| chrony | 0 | Distinguish public-domain grammar from Bison skeleton exception and check actual parser generation. |
| netmask | 2 | netmask.h and u128.h lack matched terms. Preserve Stone and Lear credits. |
| vconfig | 1 | vconfig.h. Resolve Library GPL v2+ in vconfig.c vs GPL-2. Separate MAC VLAN credits and confirm ebuild purge before rebuild. |

Merge only matching evidence.json owners and sources/wave32part07 into
the coordinator's private inputs. Use explicit texts since review_notices.py
pins an older public part. Compare archive hashes and effective LICENSE,
obtain installed RESTRICT and map each actual capture path. The integration
test uses synthetic recipe rows with no packages or restrictions, expecting
two issues per target and all redistribution flags false. No captures,
dependency ownership, source obligations or license choices are certified.
