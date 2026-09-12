# Two-worker overlap and archive-name borrowing (2026-09-13)

Extend the existing bounded names/validation overlap from four workers to two.
Both stages still use the same work-stealing pool; the user-requested budget is
unchanged. Native lazy archive definitions now borrow validated names from the
input instead of allocating strings. There is no new scheduler or dependency.

Eight-pair plain-release attribution (same LLVM, exact output/cache bytes) gives
C++ 44.030 → 43.728 ms, JSON32 55.096 → 54.093 and JSON64 59.404 → 56.295 at
two workers. The overlap retains the final structural recheck, adding roughly
1.4–1.8M instructions in exchange for concurrent execution and pool reuse.
Four/eight-worker routing is unchanged; those control timings are noisy.

Fresh Rust PGO uses the unchanged native/Lua/zlib/regex training corpus and LLVM
backend. All six four-worker warm medians lead SDK22, SDK22+rpmalloc and the
LLVM23 snapshot. JSON32 is close: 52.517 vs 53.227 ms for the tuned SDK. SQLite
has noisy samples (32–43 ms), so its 36.056 ms median versus the prior candidate's
33.189 ms needs a focused confirmation, not an invented optimization attribution.
Its instruction count is essentially unchanged (160.118 → 160.109M).

The eight-pair two/eight/default-worker sweep leads both SDK arms on eight of
nine rows. Two-worker JSON32 remains effectively tied/slightly behind the tuned
SDK: 55.842 vs 55.723 ms. Two-worker JSON64 is also close, 55.562 vs 55.624 ms.
All eleven native/partial-final/Rust fixtures lead SDK22 and LLVM23. Runtime,
requested exports, output determinism and cache/input integrity checks pass.
These are descriptive screens, not comprehensive-leadership acceptance.

## Rejected alternatives

- Trusting the archive index to skip unused bitcode metadata avoids work that
  LLD actually performs: LLD rejects corrupt unused bitcode headers. Removed.
- Definition-only metadata preserves that validation but needs to reread selected
  members. It adds 1.1–1.3M instructions and has mixed latency. Removed entirely,
  including the optional backend API. Older-backend behavior is unchanged.
- Assigning one serial stage to each of two workers removes some intermediate
  work but worsens latency: C++ 44.462 → 45.271, JSON32 55.631 → 62.968 and
  JSON64 54.959 → 56.543 ms versus dynamic overlap. Removed.

The retained archive regression covers GNU32/64 indices, missing/malformed
indices, BSD/thin archives and malformed selected/unselected bitcode, with
wasm32/64 full/ThinLTO and SDK reference checks. The pipeline regression now
requires overlap at two workers, checks identical bytes at 1/2/4/8 workers,
and rejects invalid stack use while preserving a previous output.
176 integration tests pass (nine optional skips), 36 Wasm units and strict clippy.

Source key: `d365f57b49d7f54f9feaf719f66b2b40ca88aea06bf0d3e61b9cc6c048a72faf`.
Package: `/tmp/bald-wasm-hostlto.CvvsHG/two-worker-pgo-package`.
Training: `/tmp/bald-wasm-rust-two-worker.VvQ2jW`, retaining 29,748 unchanged and
17,536 fresh records; the repository-wide profile remains unchanged.
Raw measurements, commands and replay helpers: `two-worker-overlap-records.tar.gz`.
