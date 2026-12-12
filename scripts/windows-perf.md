# Windows performance targets

Native Windows application benchmarks against the RAD Linker and LLD. Host
setup is in [Native Windows bootstrap](README.md#native-windows-bootstrap).

Results are in [BENCHMARKS.md](../clanker-docs/BENCHMARKS.md#pecoff-windows). They are
fresh full links with warm caches and say nothing about cold-disk performance.

## Targets

RAD's [published benchmark](https://github.com/EpicGames/raddebugger#the-rad-linker)
uses these applications:

| Target | Published configuration | Reproduction status |
| --- | --- | --- |
| Chrome.dll | Windows x64; other build flags and source revision unspecified | Public Chromium source; reproduced below |
| UE5 Editor | Win64 Shipping | Needs the corresponding Unreal source/build inputs |
| Fortnite Game | Win64 Debug | Needs Epic's game source or a supplied link reproduction |

RAD's chart (RADLink 0.9.13 on a 64-core Threadripper PRO) is not a baseline
for other machines: run RAD on the same host as Bald. No UE5 or Fortnite
result is claimed.

## Comparison rules

- Replay identical inputs with matching GC, ICF, LTO, debug and incremental
  settings. Record unsupported flags as compatibility failures; never drop
  them silently from one linker's command.
- Validate every output. A successful link and a parseable PDB do not
  establish debug equivalence: check execution, source breakpoints, typed
  locals and stack walking.
- Include RAD's large-pages mode as its own arm; never compare only against a
  weaker RAD configuration.
- Time links through pipes as well as to files.

RAD 0.9.28-alpha accepts `/guard:cf` but emits no CFG function table and no CET
compatibility metadata; Bald and the reference outputs keep both. RAD's Chromium
command drops only the unsupported `/OPT:NOLLDTAILMERGE` and uses RAD
equivalents for the timestamp and environment settings. Results therefore
compare usable full-debug outputs with this recorded difference, not identical
security behavior.

## Chromium

### Preparation

The checkout is pinned at `775573f259685e606bca03d8e1fea309ec1c9f58` under
`D:\chromium\src`. Follow the pinned
[Chromium Windows build instructions](https://chromium.googlesource.com/chromium/src/+/775573f259685e606bca03d8e1fea309ec1c9f58/docs/windows_build_instructions.md)
(Visual Studio 2026, ATL/MFC, SDK 10.0.28000, SDK debugging tools). Beyond
`scripts/setup-windows.ps1`, Chromium needs the
`Microsoft.VisualStudio.Component.VC.ATLMFC` and
`Microsoft.VisualStudio.Component.Windows11SDK.28000` components, plus the SDK
installer's `OptionId.WindowsDesktopDebuggers` feature; the VS component alone
does not supply `dbghelp.dll`.

`scripts/prepare-windows-chromium.ps1` does all of this section's steps,
including the build below (about two hours at `-j 32`; googlesource.com
rate-limits parallel fetches, so it syncs with four jobs and retries).

On a fresh machine, clone
`https://chromium.googlesource.com/chromium/tools/depot_tools.git` and run
`fetch --no-history --nohooks chromium` in the parent directory. Record the
resolved revision and keep it fixed during an experiment. Use **cmd.exe** for
depot_tools, as upstream recommends:

```bat
set DEPOT_TOOLS_WIN_TOOLCHAIN=0
set vs2026_install=C:\BuildTools
set PATH=C:\src\depot_tools;%PATH%
cd /d D:\chromium\src
call gclient runhooks
```

`out\BaldPerf\args.gn` selects a monolithic native-object link with full
compiler debug records. It is not an official Chrome build, which may enable
ThinLTO:

```gn
is_component_build = false
is_debug = false
symbol_level = 2
use_thin_lto = false
use_remoteexec = false
target_cpu = "x64"
```

Run `gn gen out\BaldPerf`, then
`autoninja -C out\BaldPerf -j 24 -d keeprsp chrome`. Capture the final
`chrome.dll` link command and keep its response file. LLD's `/reproduce:PATH`
can package the inputs; see Chromium's
[linker reproduction instructions](https://chromium.googlesource.com/chromium/src/+/main/docs/clang_gardening.md#linker-error).

### Fast iteration

```powershell
Set-Location C:\src\bald
. .\scripts\windows-env.ps1
uv run --script scripts/bench-iterate-chromium-windows.py
```

This builds Bald (uncommitted edits included; sources are fingerprinted, so
transfers that preserve old mtimes still rebuild) and runs one Chromium link
with `--stats` and native checks. It is one as-is-cache sample, not a
measurement.

### Full comparison

```powershell
Set-Location C:\src\bald
. .\scripts\windows-env.ps1
uv run --script scripts/bench-chromium-windows.py --rounds 6 --include-lld
```

`bench-chromium-windows.py` replays the captured command with one warmup per
arm and `--rounds` balanced rounds (default 6). `--include-lld` adds an LLD
arm. `--rad-large-pages` adds RAD with large pages; it fails rather than
falling back if `SeLockMemoryPrivilege` is missing, and never grants it.
Leave it out of routine runs: on Chromium it is within noise of plain RAD, and
RAD's output differs every link, so each sample costs the full checks and a
new archive copy (about 10 minutes and 50 GB a run).

Run the native allocation check on its own in the benchmark's Windows login
with `cargo run --locked --quiet -p bald-test-support-python --example windows_large_pages_probe`.

The harness requires a clean checkout and a quiet host. Outside the timers
each output is validated and copied into a content-addressed archive
(`--artifact-root PATH`; each Chromium run keeps about 110 GB). Each arm
links to a fixed path, so an output byte-identical to one already validated
for that arm reuses its validation (`reused_from`) instead of rerunning the
probes. The archive is reread once when the run is validated;
`--archive-report` rereads it again.
`--validate-report`, `--archive-report` and `--finish-report` recheck or
complete a finished run without relinking.

### Native probes

The harness runs the probes in `scripts/windows-probes/`:

- `chromium-runtime-probe.ps1` runs a headless DOM check with a fresh profile.
- `chromium-runtime-system-probe.ps1` runs that probe as a temporary SYSTEM
  scheduled task. Under an SSH logon even the original Chromium build fails
  DPAPI initialization; the SYSTEM context is a headless smoke test, not
  interactive-user parity.
- `chromium-debug-probe.ps1` uses LLDB 22.1.8's native PDB reader with its
  Python 3.11 runtime. It checks the breakpoint at `chrome_main.cc:152`,
  initialized members of `content::ContentMainParams`, sandbox-pointer
  equality, and the stack through `MainDllLoader::Launch` and `wWinMain`. The
  SDK's CDB cannot read these application types even in LLD's PDB.

## Public application suite beyond Chromium

| Program | Pin | Configuration |
| --- | --- | --- |
| Godot editor | `4.4.1-stable`, `49a5bc7b616bd04689a2c89e89bda41f50241464` | x64 LLVM, optimized full editor, full PDB; D3D12 disabled; Vulkan/OpenGL enabled |
| ripgrep | `15.1.0`, `af60c2de9d85e7f3d81c78601669468cf02dabab` | x64 MSVC Rust release, full debuginfo, default features |
| SQLite shell | 3.50.4 amalgamation | x64 Clang `/O2 /Z7 /MD`, FTS5 and RTree enabled |
| Clang compiler | LLVM 22.1.8, `ca7933e47d3a3451d81e72ac174dcb5aa28b59d1` | Optimized native x64 build, X86 target backend, full embedded compiler debug records |
| LLD linker | Same LLVM revision | Standalone multi-format linker, X86 target backend, optimized full debug build |
| Blender | 4.5.3, `67807e1800cc48cc7bff3c793525e1179a4d64ca` | Release with full PDB; PCH/unity builds and precompiled GPU kernels disabled; Cycles retained |
| O3DE MultiplayerSample | O3DE `2610.0`, `b6122815be0e5cd2a76d91d58773e744229f1e81` (with o3de-extras and the sample at `2610.0`) | Monolithic game launcher, MSVC, O3DE's profile configuration: unity builds, `/Zi` compiler PDBs |

All use full PDB output, GC and ICF, without LTO or incremental linking. They
are public breadth targets, not reproductions of RAD's UE5/Fortnite inputs.
O3DE's networked shooter sample comes closest: one game executable linking
an engine's renderer, physics, animation, networking, scripting and UI, from
MSVC objects whose types are in 145 compiler PDBs (1.8 GB) rather than the
objects. Its clang-cl build crashes at startup in O3DE's allocator (AVX code
for an under-aligned object), so it uses O3DE's primary compiler.
Build choices follow upstream guidance for
[Godot](https://docs.godotengine.org/en/stable/development/compiling/compiling_for_windows.html),
[ripgrep](https://github.com/BurntSushi/ripgrep/blob/15.1.0/Cargo.toml),
[SQLite](https://www.sqlite.org/howtocompile.html),
[LLVM](https://llvm.org/docs/CMake.html) and
[Blender](https://github.com/blender/blender/blob/v4.5.3/build_files/cmake/platform/platform_win32.cmake).

### Preparation

From `C:\src\bald`:

```powershell
. .\scripts\windows-env.ps1 -Quiet
$ErrorActionPreference = 'Continue' # Native compiler stderr is diagnostic output in Windows PowerShell 5.1.
# Server Core needs its application compatibility component for dinput8.dll.
.\scripts\setup-windows-apps.ps1
# If setup returns 3010, restart Windows and reload windows-env.ps1 first.
uv run --script scripts/prepare-windows-apps.py --jobs 24
uv run --script scripts/prepare-windows-llvm.py --jobs 24
uv run --script scripts/prepare-windows-blender.py --jobs 24
uv run --script scripts/prepare-windows-o3de.py --jobs 16
uv run --script scripts/bench-windows-apps.py
```

O3DE keeps its gem registry and downloaded third-party packages under the
root (`o3de-home`, `o3de-packages`), not the user profile. Its preparation
fetches only the two Git LFS images the launcher embeds, and accepts one
change to a checkout: registering the sample pins its `engine_version` to
the engine's. The capture records each compiler PDB at the path its objects
name and keeps a copy beside the archive naming it, where LLD, `link.exe`
and Bald also look. RAD reads only the named path, so benchmark a restored
capture at its original root (see the prebuilt artifacts section of
`README.md`).

`setup-windows-apps.ps1` installs the
[Server Core application compatibility component](https://learn.microsoft.com/en-us/windows-server/get-started/server-core-app-compatibility-feature-on-demand)
from a temporary SYSTEM task, because Windows Update rejects the SSH logon
token. It keeps servicing logs and never restarts Windows itself.

Preparation clones pinned sources under `D:\bald-workloads` (`--root`),
compiles once, and captures the final link before temporary Rust/SCons
response files disappear. A changed recipe needs a separate `--root`.
SCons is pinned to 4.10.1, the release that supports Visual Studio 2026.
Blender's CRT/shared libraries are hardlinked into each sample directory from
a copy on the output volume, because Windows rejects cross-volume junctions
for these activation contexts.

### Comparison

`bench-windows-apps.py` runs Bald, RAD and RAD with large pages in blocks of
six rounds in which every linker takes each position and follows each linker
equally often (`--rounds`, 12 by default, must be a multiple of six; simple
rotation does not balance predecessor effects). RAD outran LLD on every one
of these applications, so LLD runs only with `--include-lld`, in blocks of
eight rounds of four linkers. `--bald-no-large-pages` instead adds the same
Bald with `BALD_LARGE_PAGES=0` (also in blocks of eight rounds of four), as
an ordinary desktop terminal runs it: UAC removes the lock-memory privilege
from a non-elevated token. Its paired ratio over Bald is what their absence
costs; on a host without the privilege both arms take ordinary pages, so
check the report's `large_pages_preflight`. The two options cannot be
combined. Chromium's benchmark keeps LLD, which beats
RAD there. Link wall time includes
linker subprocesses such as resource conversion. Every sample's output must
pass execution plus a live LLDB breakpoint, typed-value and stack check. Each
round of a linker links to the same path (`<app>/link-<arm>/`), so a
deterministic linker writes identical bytes each round: bytes already
validated in the workload reuse that validation and are not kept again; new
bytes are validated, then kept with their sample. LLD stamps each link with
the time and a new PDB identity, so its outputs are validated and kept every
round:

| Program | Functional check |
| --- | --- |
| SQLite | Transactions, FTS5, JSON, integrity |
| ripgrep | Unicode matches, no-match exit status |
| Godot | Loads and instantiates a scene; GDScript, vectors, JSON |
| Clang | Compiles a C++ template fixture to optimized IR; reports a deliberate error |
| LLD | Links and runs a fixture returning 42; reports an undefined symbol |
| Blender | Creates a mesh and evaluates a subdivision modifier in background mode |
| O3DE | Starts every gem with the null renderer until the missing-asset fatal error dialog, then stops the process: O3DE crashes unloading modules after that error with any linker |

These are smoke and debug checks, not application test suites.
`--diagnostic --bald <existing-binary>` does one link per arm and supports no
performance claim.

### Concurrent links

The comparison above gives each link the whole machine; a build links beside
other links. `bench-windows-link-sets.py` replays many links at once inside
one job object per trial and reports the makespan (first start to last link
exit), the job's CPU time and peak commit, with paired ratios against the
first `--arm`:

```powershell
# Every link of a CPython build (46 links), in build start order.
uv run --script scripts/prepare-windows-quick-apps.py --root D:\bald-workloads\linksets --only cpython --all-links
uv run --script scripts/bench-windows-link-sets.py --output link-sets.json --jobs 1,8,48 `
  --arm main=<bald.exe> --arm candidate=<bald.exe> --arm lld=C:\bald-tools\llvm-22.1.8\bin\lld-link.exe `
  --set D:\bald-workloads\linksets\cpython-links `
  --pile D:\bald-workloads\curl-capture:12 --pile D:\bald-workloads\cpython-capture:48
```

A `--set` runs a build's links with at most J at once (`--jobs`); a `--pile`
starts N copies of one captured link together. `--all-links` captures with
`BALD_CAPTURE_MATCH=*` and needs a fresh `--root`, since the build must link
again; it records each library directory once per set rather than per link.
Links must exit 0 and write their image and PDB; the images are not run.
Short links (cache-domain placement) and per-link fixed costs that a single
link hides, such as reopening a shared compiler PDB per object, show here.

### Iteration

```powershell
. .\scripts\windows-env.ps1 -Quiet
uv run --script scripts/bench-iterate-windows-apps.py --only blender
uv run --script scripts/bench-iterate-windows-apps.py --only clang lld
```

`--only` is required. Input-hash reuse misses same-size edits with restored
timestamps; `--fresh-inputs` forces hashing. Iteration samples support no
competitive claim. Over SSH, batch source transfers through one
ControlMaster connection and invoke the runner once.

## Incremental edit replay

`bench-incremental-windows.py` replays source edits to a Debug LLVM build
and times each arm's relink of `clang.exe`:

| Arm | Command |
| --- | --- |
| `bald-incremental` | `/INCREMENTAL` with the relink cache |
| `bald-full` | `/INCREMENTAL:NO`, `BALD_CACHE=0` |
| `link-incremental` | MSVC `link.exe /INCREMENTAL` |
| `lld`, `rad` | full links |

```powershell
. .\scripts\windows-env.ps1 -Quiet
uv run --script scripts/bench-incremental-windows.py --prepare-only --root C:\bald-workloads
uv run --script scripts/bench-incremental-windows.py --root C:\bald-workloads --bald <bald.exe> --steps 12
```

`--edits-per-file` (default 3) revisits each file, as an edit loop does.
The edit kinds are `lines`, `body`, `helper` and `print` (an `#include` and
a C library call); `--kinds call` adds the call without the `#include`. Each
link is timed until the output is complete and the build's pipes are
released, as Ninja or MSBuild would wait; `/INCREMENTAL` records the next
patch's state after that, and the next link waits for it. Before the next
arm the harness waits, untimed, for that recording to finish. Step 0 clears
every arm's output, so it is a fresh link even after an earlier replay; one
untimed link per arm first keeps step 0's first arm from also paying the
linker's first start.
`--equivalence-every N` checks behaviour too: every N steps it compiles
three LLVM sources with the patched, fully linked and LLD-linked
`clang.exe` (copied to one path, with `/Brepro`) and requires
byte-identical objects; `--deep-every N` reads the whole PDB back and
stops LLDB in an edited file.

Each link runs once per replay; for a scored table, run five replays
with `--order-offset 0` to `4` (each arm then takes the fresh link first
once) and combine their `replay.json` reports with
`summarize-incremental-windows.py`. Reboot first.

### Commit series and two Balds

Real commits say more than synthetic edits about whether `/INCREMENTAL`
pays. `--series NAME` replays a pinned range of first-parent commits from
`scripts/incremental_series.py` (base, head and commit count, fetched into
a shallow checkout when missing, refused if the count differs); `--commits
BASE..HEAD` replays any other range.

`--baseline <bald.exe>` adds a `baseline-*` twin of each Bald arm, linked by
the second binary from the same inputs in rotated order, and ends the
replay with `PAIRED` lines: both totals, their ratio and the median step
ratio. That is how to compare two Bald commits on one series:

```powershell
uv run --script scripts/bench-incremental-windows.py --root C:\bald-workloads --series llvm-22.1 `
  --arms bald-incremental bald-full --bald <candidate.exe> --baseline <previous.exe>
uv run --script scripts/bench-incremental-windows-apps.py --series godot-4.4 --validate `
  --arms bald-incremental bald-full --bald <candidate.exe> --baseline <previous.exe>
```

`bench-incremental-windows-apps.py` replays edits or series through an
application's own build: Blender, O3DE and Godot as captured, CMake's MSVC
Debug build (`cmake-debug`) and ruff's Cargo dev build (`ruff`; prepare both
with `prepare-windows-quick-apps.py --only ruff cmake-debug`). For ruff each
arm runs `cargo build` in its own target directory with its Bald as rustc's
linker; `time-link.py` times the link, and the totals also give the whole
`cargo build` time a developer waits for. Its edits are Rust statements at
the top of a function, in the same kinds as the C++ edits.

| Series | App | Commits |
| --- | --- | --- |
| `llvm-22.1` | Debug `clang.exe` | LLVM release/22.x, 22.1.1 to 22.1.8 |
| `godot-4.4` | Godot editor | the 4.4 branch after 4.4.1-stable |
| `blender-4.5` | Blender | the 4.5 release branch after 4.5.3 |
| `cmake-debug-3.31` | CMake Debug | 3.31.10 to the captured 3.31.12 |
| `ruff-0.14.9` | ruff dev | the 30 commits before the captured 0.14.9 |

Read a Bald link's outcome from its `--stats` log (`link-<step>.log` in the
arm's output directory): `patch-link` patched, otherwise the `declined:`
lines say why it linked in full. A `print` edit first declines with
`archive selection dependencies changed` and then patches after selecting
archive members again.

## Profiling

`--stats` reports PDB collection, type merging, names, module writing, symbol
indexes, streams and MSF serialization as separate phases. For sampled CPU
stacks and page faults, see [Native Windows CPU and page-fault profiles](windows-cpu-stacks.md).

A link's CPU hot spots can also be studied off the box: add
`/reproduce:<tar>` to the captured command, copy the tar, and replay its
`response.txt` with Bald on Linux (named `lld-link`). File mapping, page
faults and large pages behave differently there, so check any timing on
Windows.

## Regression commands

In an initialized Windows shell:

```powershell
cargo test -p bald-bumpalloc -p bald-pe-pdb
cargo test -p bald --test pe --test pe_archives_comdat --test pe_imports --test pe_exports --test pe_options_debug --test pe_compat
cargo build --locked -p bald --release
. .\scripts\windows-env.ps1 -Quiet
$env:BALD_TEST_PDB_DIRECTORY = 'C:\Users\Administrator\bald-results\pdb-validation'
$env:BALD_TEST_PDB_VARIANT = 'gc-icf'
cargo test --locked -p bald-test-support-drivers --test pdb_debugger windows_pdb_debugger_validation -- --ignored --nocapture
$env:BALD_TEST_PDB_VARIANT = 'type-server-gc-icf'
cargo test --locked -p bald-test-support-drivers --test pdb_debugger windows_pdb_debugger_validation -- --ignored --nocapture
cargo test --locked -p bald-test-support-python --test tooling chromium_comparison -- --ignored
cargo test --locked -p bald-test-support-python --test tooling windows_iterations::chromium -- --ignored
cargo test --locked -p bald-test-support-python --test tooling windows_app_comparison -- --ignored
cargo test --locked -p bald-test-support-python --test tooling windows_iterations::apps -- --ignored
cargo test --locked -p bald-test-support-python --test tooling windows_link_sets -- --ignored
```

Two import cases that need GNU dlltool run on Linux only.
