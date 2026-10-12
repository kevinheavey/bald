# Current-main validation before adoption

Status: predeclared, unmeasured. No production change adopted.

The outlined design passed independent confirmations on archived 6ddb12cc6: LibreOffice fresh/fork uses 4.76% less time; Clang reuse/fork uses about 0.40% less time and passes the stronger 0.5% noninferiority gate. Its independent 24-case matrix is still running.

Code layout is a plausible contributor to the inactive-path cost. Therefore before adoption, verify the same candidate on current-main snapshot 9fe55b03c51851a21fde49c789948ab426b684e5. The three changed files are unchanged between the archived baseline and this snapshot. The source archive is pinned in `source.json` and contains current committed code, keeping unrelated working-tree changes untouched.

Build and test only after the outlined matrix is complete and qualifies under its 50-comparison reporting. Build incumbent then candidate in one private source path with the same toolchain/profile, preserve immutable binaries, force rebuild before measurement. Run fixed independent 256-pair Clang reuse/fork safety and 64-pair LibreOffice fresh/fork confirmation; both finish before the safety verdict. Require one-sided 99% lower control/candidate >0.995 and ordinary 95% upper >=1 for Clang. Require an established LibreOffice >1% gain under Holm reporting over these two comparisons, and no established loss. No extensions, no pooling across source snapshots. These targeted checks validate the primary gain and known code-layout risk on current main; they do not repeat or replace the wider matrix or full 84-case geomean.

Affected current-main tests/Clippy and size/wildcard guards must pass. X86 loaded machine code/data/layout checks use a current-main control and candidate. No GitHub CI is invoked.
