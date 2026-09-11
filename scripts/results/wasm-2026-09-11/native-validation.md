# Remaining Wasm validation — 2026-09-11

## Hosted attempt

Published the Wasm branch and explicitly dispatched Deep validation with
`wasm_only=true`. This selects the reusable Wasm acceptance workflow and skips
ordinary ELF/Mach-O deep validation. No push or schedule triggers select Wasm.
The separate concurrency group prevents a Wasm run from cancelling a native
scheduled campaign.

[Run 34595907687](https://github.com/kevinheavey/bald/actions/runs/34595907687)
was accepted, but all four Wasm jobs were rejected before allocating runners.
GitHub reports: “The job was not started because recent account payments have
failed or your spending limit needs to be increased.” No build or test steps
ran. There are no repository self-hosted runners available.

The full job and annotation record is in
[native-ci-attempt.json](native-ci-attempt.json). This is an account capacity
blocker, not a test failure. Native macOS and Windows remain unverified; the
account owner must resolve Billing & plans before another hosted attempt.
No payment method or spending limit was changed.

Four host inspection tests pass locally, including dependency lookup through
Mach-O rpaths and Windows SDK directories containing spaces, system-library
handling, own dylib ID exclusion, and missing-library failures. These contracts
do not substitute for native package relocation and loader tests.

## Independent Linux SDK build

Completed the previously interrupted `/tmp/bald-wasm-sdk-recipe-check` build
through compilation and installation. This is an independent build tree, not
an install from the earlier SDK's compiled products; it resumes objects built
from the same pinned source in that tree. Source archive checksum verification
and the installed-SDK cache-hit path both pass. The quiet local machine had
ample memory, so the resumed compilation used 32 jobs; package checks used two
linker threads. No performance claims are made from this build run.

The fresh SDK produces a working package. Relocation and packaged LLVM loading
pass through both entry points with full/ThinLTO and wasm32/wasm64, including
missing-library and output-preservation checks. All 52 isolated links pass
without host LLVM. This closes the independent Linux SDK build gap.

Evidence: [SDK identity](clean-sdk-identity.json),
[package identity](clean-sdk-package.json),
[isolation results](clean-sdk-isolated.json).

The only remaining item from the five-area follow-up is native macOS/Windows
execution. The workflow and packaging code are ready for that attempt, but
cannot be declared validated until the hosted jobs can actually start and pass.
