# Gentoo ELF linker corpus plan

Build Gentoo packages once and replay their individual links against Bald
without recompiling the packages. Publish the full redistributable corpus
as a public, ungated Hugging Face dataset. A contributor should be able to
reproduce one failure with a revision, a case ID and ordinary HTTPS access.

The [scripts](../scripts/gentoo-corpus/README.md) implement it.
[Every package](#every-package-2026-12-24) has the final result, and
[Pilot findings](#pilot-findings-2026-12-15) records the first 300-package run. Keep the existing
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
   Treat every package as untrusted: it runs build scripts, tests and
   `pkg_*` phases from about 16,000 upstreams. Since 2026-12-17 jobs run in
   `systemd-nspawn --private-users` (container root is host uid
   0x60000000, `run-builds.py USERNS_BASE`) on a base copy and layers owned
   by that range (`shift-owner.py`), with ID-mapped bind mounts. Earlier
   runs used nspawn without a user namespace. Replays and startup checks
   run in read-only, network-less bubblewrap. Check stored objects against
   their hashes before a release. Publish no host details: `build-dataset.py
   scrub_host` replaces hostname, kernel build and corpus paths in probe
   output.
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
| `runtime.parquet` | Per startup-checked package: base, dependency and target binary packages (as objects), output placement and the reference linker's startup-probe results |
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

## Broader test discovery and evidence (2026-12-22)

The 250 packages below were the first sample. The v7 table has 5,182
attempts for 4,699 selected packages. Of those packages, 2,769 had evidence
of activity on both arms and 2,482 also had two zero test exits under
the v7 classification. Treat this as a historical baseline. The new
reader found additional activity and errors hidden by successful exits.

A scan of the first distfile cache at 64 MiB found 305 more packages
declaring tests upstream. In 29 packages, 90 Automake test names matched
test programs previously linked and replayed. A wider scan extended that
set to 118 names across 33 packages. Keep test declarations distinct
from weaker clues. A Make target frequently does nothing, and a program
under a test directory might only support other tests. The
[collector instructions](../scripts/gentoo-corpus/README.md#run-paired-package-tests)
describe discovery, planning and evidence fields.

The test phase can return zero despite failures. For example, SQLite
reported 18 errors in 932,327 tests on **each** arm. In the affected
workers the Portage sandbox loaded before the address sanitizer.
Preloading the sanitizer first for those workers allowed them to execute
their assertions. Both arms then reported 978,700 tests and zero errors.
Keep the original results alongside the control. The change in test
count matters when comparing failures. A different number of failures in
unequal runs is a reason for review.

GCC's own tests use its in-tree `xgcc`, `xg++`, `gfortran`, `lto1` and
`lto-wrapper`. Preserve them for replays together with the actual plugin.
Objects with only `.gnu.offload_lto_*` can require this toolchain too.
The suite requested NVPTX explicitly in 14 cases where the device compiler
was missing. The driver communicated that choice through the environment.
Dropping the environment let those links succeed during replay. Keeping
the target names and compiler path reproduced the original failure with
GNU ld and three Bald revisions. Using the compiler's default targets
permitted missing tools. Replaying both ways separated a collection
problem from the behavior of the linker.

The libaom recipe writes a GoogleTest inventory before executing its 12
shards. The inventory has 10,159 entries. Counting the inventory as JUnit
results created 9,151 additional pass labels in the original v7 table.
Each actual run had 10,156 passes and three skips, with every inventoried
case in exactly one shard. The collector ignores the inventory.

Keep each test guest on private loopback. In the end-to-end check, the
nested Portage network sandbox could not bring up that interface. Chrony
reported 25 passes and one socket failure on each side. Both builds
passed all 26 tests with independent loopback interfaces. The collector
also checks the container exit and the end of collection before comparing
two tests. An interrupted collector can leave a usable phase exit beside
missing or stale reports.

## Package test suites (part 2, after the full run)

The smoke check runs each shipped program's first instructions only. For
runtime coverage, run the test suites of a sample of packages, built twice
from the same pinned root: once with the reference linker, once with Bald
doing every link.

- **Sample.** 250 packages, seeded, from those that built, ship linked ELF
  files, have a `test` USE flag or `src_test`, and are not `RESTRICT=test`.
  Stratify by build system (the `INHERITED` eclasses: autotools, cmake,
  meson, cargo, distutils-r1/python extension, perl, other) and by link
  count, so a few huge packages do not dominate. Record the sample and seed.
- **Builds.** `scripts/gentoo-corpus/run-tests.py` installs the
  package's dependencies, test dependencies included (`USE=test` and
  `FEATURES=test` for the target only, through `package.use` and
  `package.env`), on dependency layers as in the full run, from its own
  layer store. Two job roots then share those lower layers and run at
  once; in each, `test-one.sh` runs `ebuild ... prepare configure compile`
  and `ebuild ... test`, so the work tree and the harness's result files
  are still there afterwards. The reference arm uses the shim's recorded
  mode (LLD, or GNU ld if LLD failed); the Bald arm uses shim mode
  `test-lld`/`test-bfd`, which execs Bald under the same name (hard links
  `ld.lld`/`ld.bfd` bind-mounted at `/usr/lib/corpus/test-linker`), so the
  compiler driver and build system see the same linker name and flags. Both
  arms' links are recorded (inputs into a scratch store deleted with the
  job, not the corpus store).
- **Cap.** 30 minutes of test phase per arm (`timeout` around
  `ebuild ... test`), and 2 hours per package overall; a capped arm is
  "timed out", not a result. Packages whose test dependencies do not
  install are skipped with the reason.
- **Comparison.** Per test where the harness reports it (Meson
  `testlog.json`, CTest's `LastTest.log`, Automake `test-suite.log` and
  `.trs` files, pytest/JUnit XML, `cargo test` output), else the test
  phase's exit status. A test that fails only with Bald is rerun once in
  each arm; it counts as a Bald failure only if the reference passes both
  times and Bald fails both times. Tests failing in both arms are recorded
  but are not findings.
- **Pilot (2026-12-15).** 9 small packages (Meson, CTest, Automake,
  pytest, perl, plain make, maturin), at nice 10 beside the full run: all
  `same`; per-test results parsed for zstd (19), msgpack (5), libpng (36)
  and markupsafe (77 + 1 skipped, epytest's `temp/pytest-xml`). A forced
  rerun exercised the retest path for Automake and pytest. Bald's outputs
  differed from the reference arm's (it really linked). Two fixes came out
  of it: the test phase drops MAKEOPTS's `-l` (the eclasses pass it on as
  `ctest --test-load`, which waited indefinitely under the host's load of
  ~130), and the scratch capture store must be mode 1777 (Portage links as
  the `portage` user).
- **Cost estimate.** Two builds plus two test phases per package, about
  twice the package's full-run build time plus up to an hour of tests:
  about 100-400 worker-hours for 250 packages, so 4-15 hours of the
  96-core host at the full run's 28 workers, depending on test lengths. Results go next to the smoke check's and are published in
  the dataset as per-package outcomes (no new objects).
- **Results (2026-12-16).** Seed 20261216, 250 of a pool of 4,417; 14
  workers at `-j8`, 2 h 6 min, then 18 packages rerun in 1 h 17 min.
  Published as `test-suites.parquet` (`scripts/gentoo-corpus/tests-table.py`).
  239 `same`, 8 skipped (7 dependency plans that do not resolve with test
  USE: atuin, luasystem, luv, contourpy, kde-gtk-config, libblockdev,
  kitty; ppx_import's dependency build fails), 3 timed out in both arms
  (pyzmq, vim-classic, POE-XS-Loop-EPoll), no Bald failures. 99 packages
  gave per-test counts: 67,758 passed and 84 failed with the reference
  linker, 67,797 and 82 with Bald. 13 packages have tests failing in both
  arms (environment: no TPM, no network, sandboxed cgroups and the like);
  2 failed one more test with the reference only (elfutils
  `run-backtrace-data.sh`, one libnbd test), not rerun since they are not
  findings.
  - The one Bald failure in the first pass was elfutils `run-strip-g.sh`
    and `run-strip-nothing.sh`: they `rmdir` their scratch directory, which
    then held Bald's default relink cache. That led to moving the default
    cache to `~/.cache/bald/links` (Bald 00b0ea1d4b,
    `clanker-docs/compatibility.md`); the rerun with that build passes.
  - 17 first-pass skips were "installed set differs from plan", the
    runner's own mistake: base-system packages whose test-USE rebuild Portage
    did not schedule (pambase, gnutls, libxml2) counted as missing because
    the base's key set was taken as "everything in the base"; the check now
    skips only keys identical to the base's. The KDE ones
    (kteatime, klines, lokalize, ...) were binary-package instances
    differing between the plan and the install; the test runner now keeps
    the actual install in a private layer for that job (both arms share it)
    and records the difference instead of skipping. All 18 reruns (these
    plus elfutils, on Bald 00b0ea1d4b) are `same`; the rest of the sample
    ran on e2d1d4907f (`bald_commit` per row).

## Every package (2026-12-24)

Bald built all 9,951 packages in the tree that could be built here and that
need a linker. Of the other 9,494, 8,751 have nothing to link and 743 were not
built, none of them because of Bald.
[The table](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/tree/main/supplements/all-packages-20261224)
has a row for each package, with its reason and the result of its own tests.
About 6,200 of the 9,951 have no evidence that a test ran.

- **Bald as the only linker.** Relinking a captured link does not show that
  the package's build works with Bald, so the packages that had only been
  relinked were built and installed with it (now `rebuild.py bald`).
  `sys-boot/limine` was the one that
  failed: its configure script looks for an option in the linker's help text.
- **Languages with their own linker.** Go uses the system linker with
  `GO_EXTLINK_ENABLED=1` (79 packages). Zig links by itself, so we reran the
  LLD command it prints with `--verbose-link` (3 packages).
- **Old C code.** 317 packages needed `-std=gnu17 -fpermissive` with GCC 16.
- **Clang's `Driver/lld-repro.c`** expects LLD's `error:`, without a category.
  Bald now prints that under an LLD name (03ec366125).

### Saved inputs

9,950 of the 9,951 packages have the inputs of all their links saved, so a new
Bald can be checked without building them again
([how](../scripts/gentoo-corpus/README.md#recheck-with-a-new-bald)).
`sci-libs/pastix` is the exception: its Fortran modules fail to build now and
then.

The first plan for this missed 147 packages. Their build in the full run had
failed partway, and the links up to that point were taken for a complete
record. Check that a build finished before trusting its records.

Most records are in the published dataset. The 948 packages captured last are
only on the campaign machine, since their licenses have not been checked for
publication.

| Path on that machine | Holds |
| --- | --- |
| `/root/gentoo-corpus/full`, `/root/gentoo-corpus/store` | the full run's records and inputs |
| `/root/bald-tests-20261222.Q069woWP/batches/cap[a-z][0-9]*`, `private/capstore` beside `batches` | the later captures and their inputs |
| `/root/bald-gentoo-20261220.YrRHPXbb/roc-build2`, with the same `capstore` | rocSPARSE, hipFFT and hipRAND |

### Relinking everything (2026-12-25)

All 380,359 saved links of the 9,951 packages were run with Bald
`c2f15b26ae`. Bald linked 354,440 of them. Another 25,862 fail with the
original linker too, and 45 that it refused now link. That leaves 12:

| Links | Package | Cause |
| --- | --- | --- |
| 5 | syslinux | Bald refuses input that LLD turns into a broken program |
| 3 | aflplusplus | the sandbox lacks LLVM 21's library; the original linker fails there too |
| 2 | lapack, flexiblas | old records without the compiler's settings, so the sandbox has no `lto-wrapper` |
| 2 | libcxx, libcxxabi | a Bald bug, fixed: in GNU mode it failed when a library named only in an object's `.deplibs` was missing. GNU ld ignores that section |

It takes about two hours on 96 cores. Most of the last hour is ROCm's GPU
code, where one link can run for minutes. Every link used to make its own
network namespace. The kernel deletes those one at a time under a lock shared
by the whole host, so 210,000 of them piled up and stalled networking calls for
20 minutes. `relink.py` now makes one for the whole run.

## Pilot findings (2026-12-15)

A random sample of 300 selected packages (seed 20261215) was built on a
96-core host. The pinned inputs were stage3 `20261206T170153Z`, Gentoo tree
`57dec8dc`, GCC 16.2.1, LLD 23.1.6 and GNU ld 2.47. The run used 24 workers at
`make -j8`.

| Measure | Result |
| --- | --- |
| Selection | 17,307 of 19,445 package names selected (12,168 stable, 5,139 testing); 1,346 skipped by category, 789 unavailable, 3 fetch-restricted |
| Package outcomes | 259 built with LLD, 2 only with GNU ld, 17 failed with both (mostly GCC 16 / C23 source errors), 22 with unsatisfiable dependencies |
| Cases | 3,870 unique links after deduplication: 2,999 configure probes, 482 shipped, 329 build-internal, 52 test, 8 relocatable |
| Reference replay | Every case with complete inputs reproduced: 3,834 byte-identical outputs, 450 identical failures |
| Inputs | 16,809 unique objects, 2.34 GB, 0.61 GB as Zstandard level 6 |
| Time | 17.6 worker-hours; median package 49 s, p90 434 s; 12 Haskell packages took 6.3 of them |
| Scratch | p90 1.6 GB, maximum 10.5 GB per job |
| Sources | About 6 GB of distfiles for the built packages and the owners of their inputs, reduced by the USE flags actually installed |

The naive projection for the whole selection is about 1,000 worker-hours. That
is an overestimate: in the pilot, every Haskell job compiled GHC and its
libraries from source in parallel, because the binhost has none of them. The
full run builds packages in order of how many other packages depend on them,
so a dependency built once serves later jobs from the shared binary package
directory.

Decisions and fixes from the pilot:

- **Dependencies.** Gentoo's binhost publishes many USE variants of each
  package. Portage's suggested USE changes for dependencies are applied and
  recorded (`install-deps.py`). License changes are never made. The build
  root's `FEATURES` omits `binpkg-request-signature` because locally built
  dependency packages are unsigned. The binhost's own packages are still
  verified.
- **Rebuilt dependencies (2026-12-17).** A job's `--usepkg-exclude` (the
  binhost's binary built against other USE) also kept out the binary package
  an earlier corpus job built from the same version and USE: backfill pass 3
  compiled webkit-gtk 18 times and qttools 85 times, one job at a time behind
  the build lock. `install-deps.py` now records source builds
  (`corpus-built/`) and lifts the exclusion and the lock wait for them; a
  failed round (a slot conflict with a reused Qt package) retries with the
  full exclusion. A waiting job also held a runner slot, so pass 3 runs 56
  workers on a queue interleaved by category.
- **Store check (2026-12-17).** `scripts/gentoo-corpus/verify-store.py`
  hashed all 610,145 store objects against their names: none
  differ. It keeps a verified list, so the check before a release covers
  only new objects.
- **Replay exit mismatches (2026-12-17).** Of 236,000 Bald replays, 8 fail
  where the reference links, none a Bald bug: 5 syslinux `R_386_16` links in
  `-pie -z notext`, refused in LLD mode on purpose
  (`clanker-docs/compatibility.md`); 2 stockfish GCC LTO links
  whose assembler `.incbin`s an `nn-*.nnue` file the capture did not record
  (the reference replay passes only because LLD ignores the plugin; since
  12-18 `as-capture.py`, put first through `-B` in `COLLECT_GCC_OPTIONS` for
  GCC LTO links, records such files); 1
  snipes link aborted by thread-stack ENOMEM during the part 2 runs, which
  links on rerun.
- **Testing-keyword binaries (2026-12-18).** Many ebuilds depend on a library
  without a slot operator (KF6 on `dev-qt/qtbase:6`), so Portage reused KF6
  binary packages that `~amd64` jobs built against qtbase 6.12 in stable jobs
  with qtbase 6.11, whose links then failed on undefined `Qt_6.12` symbols
  (kpackage, blocking 23 KDE packages). 153 such binaries and 46 empty ones
  were moved to `binpkgs-quarantine/`. `run-builds.py` now gives each `~amd64`
  job the pool through its own overlay (idmapped lower, private upper), so it
  reads stable jobs' binaries but its own never reach the shared pool.
  Overlayfs cannot be idmapped on the 6.8 host kernel; its layers can.
  Known-failure notes keep the failed build log's tail (`<note>.log`): later
  attempts only log the note, so the cause used to be lost.
- **Build-host details (2026-12-18).** The builds ran on the host's kernel,
  so packages that record `uname -r`/`uname -v` (sendmail's `obj.Linux.<release>`
  directory, bpftune's version, configure banners in php, hdf5, opencv,
  parrot and others, and linux-info's `KV_FULL` in binpkg environments)
  carried the host kernel release into dataset v2. `scan-host-details.py`
  scans every store object (through compression, tar and ar members and
  compressed ELF sections) for the kernel release and version, hostname,
  addresses and corpus directory; `build-dataset.py` refuses to publish an
  unscanned object or one with a hit. Cases using such objects (about 200 of
  317,000) and runtime roots whose installed files have them (61 of 8,400)
  are excluded; binpkgs whose only hit is the saved environment are
  republished with the value replaced and their Manifest updated (1,500
  runtime roots depend on such a dbus). No object had the hostname or an
  address: the containers had their own hostnames.
- **Replay after passes 4-7 (2026-12-18).** 334,000 Bald replays. 97,000 are
  AMDGPU device-code links from ROCm (rocBLAS 91,500, rocSOLVER 4,000): Bald
  links no AMDGPU (`unsupported machine 224`, or `--lto-CGO<n>`, which it
  refuses on purpose). The dataset's `machine` column marks them; leave them
  out of Bald comparisons. Of the host links, 43 succeed where LLD fails:
  slim GCC LTO probes in LLD mode, which Bald links through GCC's plugin on
  purpose (`clanker-docs/compatibility.md`) while ld.lld reports `undefined
  symbol: main`. 3 aflplusplus links need LLVM 21's LLVMgold, which the replay
  root lacks; the reference replay fails too.
- **Passes 8-11 (2026-12-18).** With the overlay pool and the quarantine,
  all 23 blocked KDE packages built (723 links), then 124 of 153 Qt/KDE
  packages that had failed on the polluted pool (about 3,500 links) and
  stockfish, whose GNU ld links now include the `.incbin`ed network. Portage
  does not rescan the pool: after removing binpkgs run `emaint --fix
  binhost` in the build root, or jobs fail emerging an indexed binary that
  is gone. `install-deps.py` now applies autounmask's "USE changes are
  necessary" block (autounmask writes into a CONFIG_PROTECTed file the
  corpus never applies), and feeds "violates REQUIRED_USE" and "has unmet
  requirements" to `resolve-deps.py`'s solver, which tries `systemd` last
  (OpenRC root). `dev-qt/* opengl` avoids a qttools binpkg conflict. Left:
  rtabmap (fails with both linkers), krita, tokodon, marknote, fceux, and a
  tail whose dependencies are masked or keyword-only (getdata, spyder,
  pyqt6 targets, mythtv).
- **Gentoo's LLVM layout (2026-12-19).** A dotnet-sdk CMake probe in LLD mode
  with LLVM 23 bitcode failed in Bald: LLD reads bitcode itself, so the
  record has no plugin and the replay sandbox no LLVMgold, and Bald did not
  know Gentoo's `/usr/lib/llvm/<major>/lib64/LLVMgold.so` either (no clang on
  `PATH`, no resource directory under the prefix). `bald-llvm-locate` now
  searches `/usr/lib/llvm` slots and the fallback accepts `lib64`; inside the
  replay root the probe links. Replays of LLVM bitcode in LLD mode still
  lack the plugin in the sandbox; treat those mismatches as environment.
- **Second test run (2026-12-19).** Every package with tests whose full-run
  build took under 60 s and that the first sample did not cover: 2,440
  packages, 14 workers, Bald 4d9c3ed839, 3 h. 2,349 `same`, 63 skipped
  (mostly a GHC slot conflict in Haskell test dependencies), 25 timed out in
  both arms, 3 flaky (camlidl's parallel test Makefile race, a sysrepo
  mutex timeout under load, a portage mtime test the reference also fails),
  no Bald failures. `test-suites.parquet` labels the runs (`run`). The
  reference arm now captures into the corpus store and records input owners;
  `test-cases.py` lays it out for `build-dataset.py`, which publishes those
  links as `origin = test-build` cases (22,879 new in v5, mostly test
  programs and probes with test options). Test jobs read the binary package
  pool through a private overlay, and `run-tests.py` refuses a layer store
  built on another base root: part 2's first-run layers were unshifted and
  made every dependency install fail at Portage's `/var/lib/portage` chown.
  `build-sources.py`'s chroot into the base changed `/tmp`'s time, which the
  published base object includes; it restores it now.
- **Third test run (2026-12-19).** Packages whose full-run build took
  60-180 s: 1,102, Bald 827c2f1e7b, plus the 26 second-run packages the
  REQUIRED_USE solver had skipped by turning `test` off (it no longer
  toggles `test`; rows carry `rerun_of`). 1,059 `same`, 43 skipped, 24 timed
  out in both arms, roctracer's Bald build fails on purpose (AMDGPU code
  objects), and one Bald failure: wild's `linker-script.c` test links
  `-shared --dynamic-linker` under a `-T` script that leaves the headers out
  of every LOAD. Bald kept the interpreter and failed ("PHDR segment not
  covered"); GNU mode now drops it as GNU ld does (Bald 64e698ef50), and
  wild's 156 tests then pass in both arms. v6 adds these links: 58,989
  test-build cases. Replaying all 3,460 packages' test-build links with Bald
  gives 59 exit mismatches, all explained: roctracer, GCC-LTO-plugin links in
  LLD mode that LLD cannot finish, wild (fixed), and Go's `TestBadSymbol`,
  whose `cbad.so` has a symbol name patched after linking and so a stale
  `.gnu.hash`: Bald now retries such a failing link without the tables
  (Bald 23daf8c652), and that link replays as `linked`.
- **Linker.** LLD is the system linker through a shim; a package that fails is
  rebuilt with GNU ld, and both attempts' links are kept. LLD stops when
  `-L/usr/lib` (32-bit multilib) comes before the 64-bit directory, where GNU
  ld skips the incompatible library. `dev-python/pyaudio` builds only with GNU
  ld for this reason.
- **Capture.** `--dependency-file` misses several kinds of input, and each one
  broke replay until the shim recorded it:
  - GNU ld loads GCC's LTO plugin, and GCC's own build loads the plugin it just
    compiled.
  - Thin archive members: LLD's dependency file names them by their raw long-name
    reference (`/159`), and GNU ar may end that field in `/`.
  - Symlinked directories walked through by a path, such as `/lib -> usr/lib`
    in `/lib/../lib64`. Linkers report these paths only after lexical
    normalization, so every replay recreates the build root's merged-usr links
    (`root-symlinks.json`).
  - Response files that hold `-o` (GHC).
  - CMake's own `--dependency-file`. The shim reads the build's file instead
    of overriding it.

  Pilot records captured before a fix were updated by `backfill-records.py`.
  Inputs that could not be recovered make a case incomplete, and incomplete
  cases are excluded.
- **Disk.** Distfiles grew 5 GB per 300 packages. The scheduler prunes the
  least recently used ones when free space falls below 100 GB.
- **Hugging Face.** Anonymous `/resolve/` downloads are limited to 3,000
  requests per five minutes. `fetch-case.py` merges nearby objects into one
  range request and backs off on HTTP 429.
- **Corresponding sources (user decision, 2026-12-15).** Published object
  code includes glibc, GCC runtime and other GPL/LGPL files, and the
  obligation to provide their sources falls on whoever distributes them.
  Gentoo mirrors drop old distfiles, and GPLv2 does not allow relying on a
  third party's server, so pointing at the mirrors is not enough. Every
  copyleft package whose object code is published (built packages with links
  and owners of published inputs) gets its exact source archives, ebuild
  directory and the tree's eclasses in a separate dataset,
  `kheavey/gentoo-linker-corpus-sources` (`build-sources.py`). Permissive
  packages get their notices in `LICENSES.md`. The pilot needed 1.4 GB for 184
  packages. Scaling the whole tree's copyleft sources (74 GB) by the share of
  packages that link gives a full-run estimate of 35–50 GB. Builds hardlink
  each copyleft package's archives into `WORK/sources/` so distfile pruning
  keeps them. Rejected alternatives: a written offer alone (the fallback if Hub
  storage refuses), and replacing shared libraries with interface stubs (this
  loses replay fidelity, and static archives would still need sources).
