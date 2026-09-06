# Windows optimization checkpoint — 2026-09-06

Bald's full-PDB Windows link path now does less repeated archive, section, and
CodeView work. A new scored comparison is still required. The Windows server
started resetting SSH connections before that comparison could be run.

## Latest application-validated diagnostic comparison

Native report:
`C:\Users\Administrator\bald-results\windows-applications\20260906-124509\comparison.json`.
This was an explicitly diagnostic run of an uncommitted candidate, one sample
per arm, with application and debugger validation for every output. These are
observations, not scored medians or evidence of a repeatable win.

| Application | Bald | RAD | RAD large pages | LLD |
| --- | ---: | ---: | ---: | ---: |
| ripgrep 15.1.0 | 0.123710 s | 0.134081 s | 2.673426 s | 0.175193 s |
| Godot 4.4.1 | 1.463860 s | 1.324861 s | 3.578154 s | 2.271164 s |

All eight outputs passed the existing runtime and typed LLDB/PDB probes.
RAD's large-page arm became much slower during this session; ordinary RAD
remained the faster reference. Bald with `BALD_LARGE_PAGES=0` was also checked
and was slower than its default policy. No Defender exclusions were added.

For context, the earlier scored Bald medians were 0.184046 s for ripgrep and
2.172414 s for Godot, documented in [the baseline report](windows-applications.md).
Those baseline medians and the diagnostic samples above are different runs,
so they must not be presented as a scored percentage improvement.

After the diagnostic validation, contiguous ICF relocation storage reduced
Godot's refinement phase from about 40 ms to 34 ms. The later timing-only
profile is retained at
`C:\Users\Administrator\bald-results\apps-profile-20260906-164757`.
This final ICF change still needs the full application comparison.

## Implementation

- Recycle Windows medium buffers between workers and the collector, with size
  classes extending to 2 MiB; leave larger allocations on the existing checked
  VirtualAlloc/large-page path.
- Borrow validated COFF/archive names, cache name lengths and interner hashes,
  use dense archive definer tables, and parse members of activated substantial
  archives in parallel. Selected malformed members still report errors;
  malformed unused members remain lazy.
- Define both spellings of short imports immediately and retain the computed
  definition/reference state for directive aliases, avoiding repeated graph
  scans while preserving fallback and first-library behavior.
- Build COMDAT and symbol tables in ordered parallel shards, parallelize large
  reachability walks and stable section sorting, and retain exact comparisons
  for ICF and type-hash collisions. ICF relocation targets share one allocation.
- Reduce PDB temporary record/reference storage and repeated string scans,
  pre-size module streams, patch symbol records with an ordered cursor, and
  write public records in module order with independently ordered PSI/GSI
  indexes. Reuse parsed COMDAT metadata during debug collection.
- Emit standalone manifest COFF resources directly; explicit manifest inputs
  still use the XML merger and mixed raw resources still use resource tools.
- Stage medium Windows debug inputs in owned buffers and use mapped PDB output
  from 4 MiB, retaining transactional rollback and zeroed padding.

## Validation and remaining work

Linux targeted PE, archive, allocator, COFF, PDB, planning, and section tests
passed, as did workspace Clippy with warnings denied and formatting checks.
New regressions cover large cyclic GC/COMDAT graphs, malformed lazy archive
members, exact ICF hash collisions, manifest EXE/DLL and ARM64 resources,
borrowed symbol lifetimes, retained extraction state, and cross-thread medium
allocation/zeroing/reallocation.

Native unit and PE integration tests passed before the final contiguous ICF
change. Five optional GNU import/ARM64 execution probes skipped because their
external tools were absent; native x64 execution, PDB probes, resource
extraction, and the Windows allocator tests ran. Logs remain at
`C:\Users\Administrator\bald-results\apps-opt-validation\tests-{0,1}.log`.
The final ICF and additional portable unit regressions passed on Linux.

Resume by synchronizing the committed source to the native checkout, rerunning
the native tests and the diagnostic validation, then running
`scripts/bench-windows-apps.py` from a clean checkout for all three applications.
That run builds its own candidate, rotates all four arms through eight measured
rounds, validates every application/PDB, and retains each output with hashes.
Godot has not yet beaten ordinary RAD. The work is not complete.
