# Startup-seeded ARM arena experiment

Status: discovery; no production change adopted.

The rejected threshold experiments changed the shared allocator's cold path even for ineligible Clang links. This alternative reserves worker arenas only at eligible link startup and leaves `AlignArena` unchanged. The hypothesis is that a single eligible startup decision can recover page-fault savings without the repeated inactive allocator check.

Prototype: Linux AArch64, one-shot ELF, full command-input estimate in [1, 2) GiB, 512–16,383 inputs, actual initial pool 16 or 32 workers. Each worker receives an 8-MiB first block from a 2-MiB-aligned anonymous mapping. Existing memory-advice arena budget grants or declines huge-page advice. Ordinary growth and all other routes retain the old allocator. The allocation remains demand-paged, with at most 256 MiB reserved for 32 workers.

Control is the previous immutable 6ddb12cc6582335766f7e91fbc58d9231aa87e16 build. Discovery uses fixed 24 balanced pairs in all four fresh/reuse, fork/no-fork modes for LibreOffice release and Clang release (8 cells). Output digests must match. This screening is not qualification. A promising screen requires independent wider regression qualification, an independent primary LibreOffice confirmation, and a fixed 256-pair Clang reuse/fork safety check with one-sided 99% lower control/candidate bound above 0.99 before adoption. No extension of that final safety sample to obtain a pass.

No GitHub CI is run. Private source and binaries are retained on the rented ARM machine; other machines and the working repository's production files are unchanged during discovery.
