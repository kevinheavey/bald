# LibreOffice ARM arena investigation

Incumbent is the prefetch-qualified forced binary, SHA-256
`8af35747053130348b89b805bc217465abf23d75e06206a22c76ab75d9d0ef9a`.
Its runtime code/data matches the measured prefetch candidate (see the previous
follow-up). The private source is archived `38260764a` plus the fresh-only
worker route and qualified Linux ARM prefetch implementation. Main integration
base is `176d696d9`. No GitHub CI is run.

The incumbent profile retains 18,623 cycle samples, zero lost samples and no
reported out-of-order events. The flat report disables inline lookup and
call-graph rendering to avoid the previous addr2line formatter problem.
It includes descendants and cleanup outside the caller-visible fork boundary;
its kernel percentages are diagnostic, not caller-time attribution. The
instrumented trace records substantial phase fault counts (85,597 in expansion,
37,261 in resolution), but its phase durations are not performance samples.

The arena currently leaves wide-pool 2/4/8 MiB blocks on small pages, requesting
huge pages from 16 MiB. That threshold was chosen to avoid eagerly zeroing
partly used blocks on short links. `arena4.patch` tests a Linux AArch64-only
4 MiB threshold; the initial 2 MiB block retains the old policy. The existing
huge-page memory budget remains authoritative, and neither x86 nor Apple
routing changes. The host has THP enabled in madvise mode.

This is an isolated discovery experiment, not an adopted production change.
Native arena/storage tests and Clippy precede a fixed 24-pair screen of all
four LibreOffice output/fork modes, with matching initial output hashes required.
All samples will be retained; no result is claimed before completion.
