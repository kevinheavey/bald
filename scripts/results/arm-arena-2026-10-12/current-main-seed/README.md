# Current-main validation before adoption

Status: final targeted validation failed the tighter safety bound; not adopted.

The outlined design passed independent confirmations on archived 6ddb12cc6: LibreOffice fresh/fork uses 4.76% less time; Clang reuse/fork uses about 0.40% less time and passes the stronger 0.5% noninferiority gate. Its independent 24-case matrix is still running.

Code layout is a plausible contributor to the inactive-path cost. Therefore before adoption, verify the same candidate on current-main snapshot 9fe55b03c51851a21fde49c789948ab426b684e5. The three changed files are unchanged between the archived baseline and this snapshot. The source archive is pinned in `source.json` and contains current committed code, keeping unrelated working-tree changes untouched.

Build and test only after the outlined matrix is complete and qualifies under its 50-comparison reporting. Build incumbent then candidate in one private source path with the same toolchain/profile, preserve immutable binaries, force rebuild before measurement. Run fixed independent 256-pair Clang reuse/fork safety and 64-pair LibreOffice fresh/fork confirmation; both finish before the safety verdict. Require one-sided 99% lower control/candidate >0.995 and ordinary 95% upper >=1 for Clang. Require an established LibreOffice >1% gain under Holm reporting over these two comparisons, and no established loss. No extensions, no pooling across source snapshots. These targeted checks validate the primary gain and known code-layout risk on current main; they do not repeat or replace the wider matrix or full 84-case geomean.

Affected current-main tests/Clippy and size/wildcard guards must pass. X86 loaded machine code/data/layout checks use a current-main control and candidate. No GitHub CI is invoked.

Current-main local affected tests (24) and Clippy pass. Current-main native ARM affected tests/Clippy pass and a forced rebuild is byte-identical to the measured candidate. EPYC and Ryzen current-main builds have identical loaded machine code, addresses and sizes. Six read-only data words change only panic source line numbers in `bald-input-storage` by 46 lines; build IDs differ. The binary hash pair is identical on both x86 hosts. Their sources use separate new private directories; previous private sources remain restored.

Fixed current-main confirmations are complete (640 samples). LibreOffice control/candidate is 1.063854 [1.051132, 1.076730], about 6.00% less time, an established >1% gain under two-comparison Holm reporting. Clang control/candidate is 0.997841 [0.993231, 1.002473], with a one-sided 99% lower 0.992363. It has no established zero-margin slowdown but fails the predeclared >0.995 bound. No sample extension is used. The design remains unadopted; grouped existing-API seeding tests a distinct implementation without added dependency edges.
