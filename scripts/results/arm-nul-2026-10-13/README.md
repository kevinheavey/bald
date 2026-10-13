# Linux ARM bounded string-table scanning investigation

Baseline: committed main `16a2411f8d3d5e0b996bb95c0be586307ac434f3`, same isolated native build as the output-unmap investigation. No GitHub CI.

Current source uses a scalar byte-at-a-time NUL scan on ARM, including symbol and section-name parsing. X86 already selects libc strlen when the slice ends in NUL. Prototype grants Linux AArch64 the same proved-terminated libc path; unterminated slices retain the bounded scalar fallback. Apple ARM and x86 retain their original implementation. Existing exhaustive hash/name tests cover terminated, unterminated, empty, misaligned and truncated inputs.

Independent of the unmap prototype. Discovery: sixteen balanced pairs in all four modes of LibreOffice release, Clang release and TensorFlow debug; exact output hashes before timing. No early stopping or pooling into final qualification. Only independently qualified gains may be adopted. Production unchanged pending evidence.
