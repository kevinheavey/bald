# Large real PE programs

`scripts/hunt-pe-programs.py` links large Windows programs with the pinned LLD
and with both of Bald's layouts, plain and incremental. It runs
[the Lean checker](link-pe-image.md) on each file, compares what the checker read
from Bald's file with LLD's, and compares what x64 and i386 programs print
under Wine.

```sh
uv run --script scripts/hunt-pe-programs.py WORK                # everything
uv run --script scripts/hunt-pe-programs.py WORK capture-lld c-lua
uv run --script scripts/hunt-pe-programs.py WORK --bald EXE --keep godot
```

`WORK` keeps downloads and builds, 23 GB for everything.

The comparison covers headers, imports, exports, thread-locals, load
configuration, resources and the unwind record of every function. Addresses may
differ, so functions are compared by size and record, as a multiset. That also finds
functions that only one linker folded or dropped.

## Programs

| Names | What | Machines | Run |
| --- | --- | --- | --- |
| `capture-*` | SQLite, ripgrep, LLD, Clang, Godot, Blender and O3DE as MSVC-style links recorded on Windows | x64 | All but Blender and O3DE |
| `capture-ripgrep-*`, `capture-lld-*` | The same with `/opt:noref`, `/fixed`, `/guard:cf`, delayed DLLs or merged sections | x64 | Yes |
| `llvm-*` | MSYS2's static LLVM and Clang as a program, a program without unused code, and one DLL | ARM64, i386 | i386 programs |
| `c-*` | SQLite (also as a DLL), Lua and Zstandard, by Clang and GCC | x64, i386, ARM64 | Not ARM64 |
| `cxx-catch-*` | Catch2's own tests, which throw a lot, by Clang and GCC | x64, i386, ARM64 | Not ARM64 |
| `rust-*` | ripgrep for the four MinGW targets | x64, i386, ARM64 | Not ARM64 |

The recorded links lack Microsoft's libraries, which may not be passed on.
`verification/pe_link_real/crt.cc` replaces their static part, with import libraries
made from the exports of Wine's DLLs. A few names that neither has stop
the program if it uses them.

MSYS2 deletes old packages, so its programs use the newest version. All other
downloads are pinned.

## What it found

| Found in | Fault | Fixed |
| --- | --- | --- |
| Blender (`openxr_loader.lib`) | ICF folded `catch` blocks that had the same code but different cleanups. The file had two unwind rows for one address. LLD 23 does this too, so the script expects its Blender to be refused. | Yes |
| MSYS2's ARM64 LLVM | Bald refused objects whose call-graph profile has stale symbol indices, which `llvm-strip` leaves | Yes |
| LLD, Clang | ICF did not look behind weak names. MSVC's virtual tables name destructors that way, so the tables and destructors never folded. Only size was lost. | Yes |
| All large files | The checker took over a minute for O3DE. Compiled with `compile-lean.py --opt 2` it takes 7 seconds. | Yes |

The checker accepted all the files that it should have.

These are not faults, but good to know:

- The incremental layout of the i386 LLVM DLL is 768 MB, against 233 MB for the plain
  one. For ARM64 the difference is 10%.
- LLD and Bald refuse `--icf=all` for MSYS2's i386 archives, because their
  tables of significant addresses have stale indices.
- GCC's i386 `<iostream>` leaves an undefined name that nothing uses. LLD and Bald
  refuse it. GNU ld does not.

## Runs

The last full run was on 2026-12-23 with LLD 23.1.5. All 52 programs passed, each linked three
times. It took 7 minutes on 4 cores with the downloads and builds in place, and
found nothing new. The largest were O3DE (391,116 functions), Blender
(203,318) and the ARM64 LLVM DLL (225 MB).

There is no CI job. The faults only showed in links that need gigabytes of downloads,
and each has a small Rust test. Images for two machines (ARM64EC) are
[not supported](pe-runtime.md#what-it-rejects) by the checker, and ARMv7 is not either.
