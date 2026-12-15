# Gentoo ELF linker corpus plan

Build Gentoo packages once and replay their individual links against Bald
without recompiling the packages. Publish the full redistributable corpus
as a public, ungated Hugging Face dataset. A contributor should be able to
reproduce one failure with a revision, a case ID and ordinary HTTPS access.

This is a proposed compatibility suite. Keep the existing
[benchmark workloads and scorecards](BENCHMARKS.md) unchanged. Keep all
captures, archives, bulk metadata and raw reports outside the Bald repository.

## Scope and capacity

Start with Linux x86-64 ELF, one pinned Gentoo profile and toolchain,
optimized builds without full debug information or LTO. Record exceptions.
Select one version per category/package, preferring stable amd64 and then
testing where the profile permits. Report masked, unavailable and conflicting
packages separately. Record dependency versions and effective USE flags.
Keep later architectures, debug builds and LTO in distinct configurations.

The survey of [Gentoo at 737583d](https://github.com/gentoo/gentoo/tree/737583d0085f83314e812fdf003da11326557536)
found 19,445 package names. Recipe markers and Debian amd64 package matches
suggest roughly 10,000 might produce native code. Some use a language's own
linker. Measure actual external linker use across the tree before drawing
coverage conclusions. Count packages and invocations separately.

| Planning input | Evidence or assumption |
| --- | --- |
| Sample | 24 C/C++ projects and ripgrep built from upstream sources on Linux, including configuration probes |
| Captures | 1,026 LLD reproductions, 7.28 GB of file contents before deduplication and 36.4 MB after whole-file SHA-256 deduplication and Zstandard level 6 compression |
| Build time | 328.5 CPU-seconds and 103.5 seconds elapsed with four vCPUs, two concurrent projects and two jobs per project |
| Full build projection | Roughly 150–200 CPU-hours for one pass, scaling by the size and language mix of 5,611 matched Debian sources |
| Initial allocation | Allow 300–500 CPU-hours, 1 TB of build scratch and 250 GB for a projected 30–80 GB compressed corpus |

These are small-sample estimates. The builds used cached sources and
dependencies. Portage setup, fetching, installation, storage processing,
retries and a separate control build cost extra. Large browsers, compilers
and scientific libraries could dominate. At 75% utilization the allocation
corresponds to 12.5–21 hours on 32 comparable CPUs. Measure peak scratch
usage, CPU time, unique bytes and package coverage as the build progresses.
Revise concurrency and capacity after the first large builds.

## Capture and replay

1. Freeze the tree, stage image, profile, build flags and compiler/linker
   versions. Build in disposable workers. Checkpoint per package so a broken
   dependency or exhausted worker does not discard earlier work.
2. Observe the final linker after compiler-driver expansion. Start from
   [the argv recorder](../scripts/capture-linker-invocation.py) and the
   [application benchmark's input tracing](../scripts/bench-captured-apps.py).
   Use LLD's `--reproduce` for supported ELF links. Preserve the original
   argument order and bytes, working directory, response files, linker
   scripts, resolved libraries, startup objects and thin archive members
   before the build cleans up. Check that the selected linker actually ran.
   Label bypassed links and unsupported inputs.
3. Separate configuration probes, build tools, tests and shipped artifacts.
   Record the reference exit status, output kind and diagnostics category.
   Keep expected failures distinct from regressions. For failed package
   builds, retry with GNU ld under the same configuration where possible.
   Record the outcome per linker. A shared failure needs triage.
4. Restore each case in a clean sandbox without the original build tree,
   network or implicit host library search paths. Verify all input hashes.
   Require the pinned reference linker to reproduce the recorded outcome.
   Quarantine incomplete cases. Preserve the original interpreter string
   and redirect writable outputs into scratch space.
5. Run Bald on the same inputs. Record unsupported options, unexpected
   success or failure, crashes, timeouts and validation results separately.
   Check ELF structure and observable behavior where supported. Repeat Bald
   links to check determinism. Different linkers can emit different bytes.
   Run package tests in isolated rebuilds for runtime coverage. See the
   [validator workflow](../scripts/validator-corpus.md) for reporting and
   control checks. Keep unpacking and compilation out of link timings.

## Dataset layout

Hash each file's original bytes once with SHA-256. Store one compressed copy
per digest across all cases, including common toolchain inputs. Preserve path
aliases and symlinks in the case metadata. A package that uses a shared blob
must be able to recover it without downloading the rest of the corpus.

| File | Contents |
| --- | --- |
| `README.md` | Dataset card with scope, versions, coverage, exclusions, licenses and replay instructions |
| `packages.parquet` | Package version, profile, USE flags, toolchain, source and patch hashes, provenance, license and build result |
| `invocations.parquet` | Stable case ID, package ID, link role, ordered arguments, working directory, required path-to-digest mappings and reference outcome |
| `objects.parquet` | Digest, uncompressed size, shard, member name, stored size and provenance |
| `data/pack-*.tar.zst` | Immutable packs targeting 256–512 MB each, grouped by related workloads and shared dependencies |
| `SHA256SUMS` | Checksums for the published indexes and packs |

Compress each payload once. If storing individually compressed objects, use
plain `.tar` packs and index byte offsets instead of recompressing the pack.
For whole-pack compression, fetch the required packs in full. Reuse unchanged
packs across releases. Derive case IDs from canonicalized invocation metadata
and input digests, excluding worker-specific temporary names. Pin dataset
revisions in regression reports.

## Public release

- Review redistribution rights for **every** input, including transitive
  libraries and toolchain files. Supply required notices, corresponding
  sources, patches and build instructions. Withhold a case if any required
  file lacks clearance. Report exclusions and publish a local rebuild recipe
  when possible. Remove private paths, credentials and unrelated environment
  data before publication. Recheck replay after sanitizing.
- Target the full eligible dataset on Hugging Face in one release. Document
  reuse for linker development, compiler research and regression testing.
  Check the [large dataset requirements](https://huggingface.co/docs/hub/storage-limits#sharing-large-datasets-on-the-hub)
  against the pack format. Use a supported representation such as WebDataset
  where appropriate, or confirm the custom layout with the Hub. Free public
  storage is best-effort. Check account capacity, retained versions,
  [request limits](https://huggingface.co/docs/hub/rate-limits) and bandwidth
  before relying on the service.
- Keep the dataset public with access requests disabled. Publish the pinned
  revision, checksums and an example case ID. Test a clean download with no
  account, token, cookies or pre-existing cache. For example, substitute the
  actual owner and dataset commit in this URL.

  ```sh
  curl -q -fL -O "https://huggingface.co/datasets/OWNER/gentoo-linker-corpus/resolve/REVISION/SHA256SUMS"
  ```

- Verify a single case and a complete download, including an interrupted
  transfer and checksum validation. If hosting terms, capacity or anonymous
  access prevent release, serve the same files through a public Cloudflare
  R2 custom domain. Keep the index paths relative so only the base URL changes.

A release is ready when each published case has a complete, cleared set of
inputs and a successful reference replay check, an anonymous user can fetch
and replay it, and the release report accounts for skipped and failed builds.
Retain Bald failures as reproducible cases. Refresh the corpus periodically
and repeat full source builds to catch integration issues that replay misses.
