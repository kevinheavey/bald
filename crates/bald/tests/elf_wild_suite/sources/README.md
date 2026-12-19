# Wild's x86-64 ELF test sources

These directories are copied unchanged from Wild's
[`wild/tests/sources/elf`](https://github.com/wild-linker/wild/tree/837de6ccdad9d155299e15f1b4e99eaf9a1cb0b5/wild/tests/sources/elf)
at revision `837de6ccdad9d155299e15f1b4e99eaf9a1cb0b5`, the revision
`scripts/difftest-wild-testsuite.py` pins. Only tests with at least one
configuration for x86-64 and a C, C++ or assembly primary source are here;
the four Rust tests are not. `common/` holds the shared runtime the tests
include.

Wild is dual-licensed MIT OR Apache-2.0; these files are used under its
[MIT license](LICENSE-MIT), which the copies keep.

To refresh, copy the same set from a newer Wild checkout, update the revision
here and in the difftest script, and rerun `elf_wild_suite`: new
configurations that Bald cannot reproduce or that disagree with GNU ld must
get reviewed entries in `../skips.txt` or `../known-failures.txt`.
