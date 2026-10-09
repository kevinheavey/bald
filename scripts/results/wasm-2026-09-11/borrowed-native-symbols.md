# Borrow native symbol names (2026-09-13)

Use the existing input lifetime, validated `Reader::name_ref`, and standard
`Cow<str>` for parsed native symbol names. Input-backed names no longer require
an owned string. Implicit import names and synthesized/wrapped names retain
ownership; maps that require owned keys still copy explicitly. Partial-output
name maps can also borrow debug/data names. No unsafe code or custom interner
is introduced.

The unit test covers borrowed function/data names, owned implicit imports,
copy-on-write renaming without changing the input, and malformed UTF-8 rejection.
37 Wasm unit tests, strict clippy and 176 integration tests pass (nine skips).
The integration suite includes wrapping, signature-mismatch stubs, partial
linking, malformed inputs and the two-worker validation pipeline.

An eight-pair plain-release screen against `033b499c`, using the same LLVM
backend and two/four workers, preserves all six output hashes and every cache
object hash/mtime. Instructions fall modestly, by about 40–120K per link.
Latency is mixed at four workers (C++ 42.308 → 41.965 ms, JSON32 51.795 →
51.983, JSON64 52.135 → 51.781); two-worker JSON improves in this noisy screen.
This is allocation cleanup, not a claimed decisive competitive speedup.
The broader optimized candidate still needs confirmation.

Raw paired observations and replay helper: `borrowed-native-symbols-records.tar.gz`.
