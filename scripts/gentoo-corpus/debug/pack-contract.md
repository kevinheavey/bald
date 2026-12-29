# Local recovery shard packaging

Use a completed, read-only capture snapshot. From the Bald checkout run

```sh
uv run --script scripts/gentoo-corpus/debug/pack.py \
  --captures recaptured --approval approval.json --replays replay-review.json \
  --metadata reviewed --needles private-host.json --distfiles distfiles \
  --source-index release/sources.parquet --out parts/part-01
```

The script uses local files only. For offline use run Python 3.11+ with
pyarrow >=17, zstandard >=0.22 and pyelftools >=0.32 already installed.
Keep the approval, replay review and host values outside the capture and
public metadata directories. Only the coordinator should supply those files.
The packer trusts the reviewer's ownership, license, recipe and tool
attestations and the replay operator's measurements. It verifies consistency
and hashes locally. It does not run capture code, linkers or uploads.

The reference is [part-01](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/tree/ccdc15369331c3f30017552b19ee2e2250848f6e/gentoo-debug/recovery-20261229-b/w001/part-01).
Use its build/run.sh directory convention. For each approved CPV replace
the slash with two underscores under --captures. Each directory contains

* status and build.ns, decimal compile exit code and elapsed nanoseconds
* effective.json from build/capture.sh
* records/links-bfd/*.json from ld-capture.py, including probes
* store/HH/SHA256.zst, or supply one shared --store instead. HH is the
  first two lower-case hex digits of the digest of the uncompressed bytes.

## Private evidence

All JSON files are UTF-8. SHA-256 values are lower-case hex. The following
approval.json fragment illustrates one target. Expand the file map, owners
and input paths to cover the entire reviewed subset.

```json
{
  "stage": "stage3-amd64-openrc-20261206T170153Z",
  "toolchain": "GCC 16.2.1_p20260926 / GNU ld 2.47",
  "release_matches": ["<input SHA-256 also in release objects.parquet>"],
  "files": {"recipes.json": "<SHA-256 of reviewed/recipes.json>"},
  "owners": {
    "app-text/tree-2.2.1": {
      "license": "GPL-2", "redistributable": true,
      "notices": ["notices/GPL-2.txt", "notices/app-text__tree-2.2.1.txt"]
    }
  },
  "packages": {
    "app-text/tree-2.2.1": {
      "cp": "app-text/tree",
      "approved": {
        "<SHA-256 of exact capture JSON bytes>": {
          "case_id": "<24 hex digits>", "role": "shipped",
          "input_owners": {"tree.o": "app-text/tree-2.2.1"}
        }
      }
    }
  }
}
```

Use build-dataset.py case_id(record) from this checkout. It normalizes GCC
temporary names. A restored public record can yield a different ID from its
published ID. Bind approval and replay to the original capture bytes.
Roles are shipped, build-internal or test. Map every input and response
file by exact recorded path. Resolve collect.py installed.json input_owners,
real paths, generated files and build-local objects during review. Every
owner must be the target or a reviewed installed base CPV. Include all
applicable license texts, exceptions and upstream notices. Review the
full record including stderr, replay environment and paths for secrets.
Supply the complete intersection with the release digest set in release_matches.

replay-review.json is an array of replay.py --json result rows augmented by
the trusted runner. Run the verified base with --linker ref-bfd --compare-bytes
in isolation. Bind each row to the file actually replayed, checking the raw
record digest before and after replay. Only mark verified after checking
the runtime tar and GNU linker digests. An example row follows.

```json
[{
  "capture_sha256": "<same capture digest>",
  "verified": true, "linker": "ref-bfd",
  "linker_sha256": "fde108f718d71b7e472a8bb78a5d0053cbd8c049c03cc3b82d734c747f48ffbf",
  "base_tar_sha256": "856d1ed53415d68899494d9f240c66e08892ae1942998cd78337d65631590843",
  "reference_exit": 0, "exit": 0, "status": "identical",
  "output_sha256": "<measured replay SHA-256>"
}]
```

Duplicate replay digests are invalid. Optional case_id must agree. Only
successful x86-64 GNU executable or shared links with depfiles qualify.
Every direct target ELF relocatable needs .debug_info and final -O0
producer flags. GCC LTO execution is excluded.

private-host.json maps names to literal nonempty strings from the build
host. Include hostname, kernel-release, kernel-version and corpus (absolute
host capture root), plus hostname-short, address-0, address-1 and any
additional sensitive strings as applicable. Use scan-host-details.py
set_needles values decoded as text, adding any missing required keys.
The packer rescans verified objects including compressed ELF sections,
capture metadata, emitted rows and attachments. Coverage depends on
providing the complete private values for the actual build hosts.

## Reviewed public files

Supply a shard-specific --metadata directory in the linked part's format.
List each public attachment and its exact SHA-256 in files. Required files
are LICENSES.md, tools/{LICENSE,fetch-case.py,replay.py},
build/{packages,prepare.py,filter.py,configure.sh,compile.sh,capture.sh,run.sh},
notices referenced by owners, root-symlinks.json, provenance.json,
recipes.json and base-recipes.json. Other reviewed single-level build and
notices files may be included. Only listed attachments are copied.
Use the reference merged-usr links and debug provenance with the same
tree, runtime, linker and source pins. Update the build details and hashes
for the actual campaign. build/packages lists exactly the target CPVs.

Target recipes contain cpv, effective (USE, LICENSE, RESTRICT, CFLAGS,
CXXFLAGS, LDFLAGS plus any other recorded fields), files mapping tree paths
including the selected ebuild to hashes, and archives. Base recipes contain
cpv, flags including LICENSE, location under var/db/pkg, ebuild_sha256,
build_environment_sha256 and archives. Review installed restrictions even
when absent from the base flags. Every archive needs file, size, sha256
and url. For pinned source URLs supply the original
[sources.parquet](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus-sources/resolve/d816a027f196fc4fa25e17e3fa50815deac0e394/sources.parquet)
as --source-index. The packer checks its pinned hash and exact CPV, path,
size and digest. For distfiles.gentoo.org mirror URLs supply the actual
archives by basename under --distfiles for hashing. No archives are copied.

## Results

Use a new destination for each attempt. Exit 0 requires every approved
capture to pass. Exit 1 writes a diagnostic shard with publishable false
in summary.json. Invalid global evidence or an existing destination fails
without installing a shard. Check exclusions.parquet and ledger.json for
reasons. Missing or malformed records without a canonical ID use the first
24 hex digits of their file digest. Excluded payloads are omitted.

Check SHA256SUMS inside the shard with sha256sum -c SHA256SUMS. Each
objects.parquet offset points to the compressed payload in a plain tar.
Packs rotate near 512 MiB. Follow the generated README for local fetch and
replay. Run python scripts/gentoo-corpus/debug/test_pack_recovery.py with
the dependencies above, GCC, ld.bfd and sha256sum for the small offline
roundtrip. The fixture uses local GNU tools and synthetic review metadata.
