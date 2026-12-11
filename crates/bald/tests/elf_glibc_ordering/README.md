# glibc DSO ordering cases

Run the regular cases with `cargo test --locked -p bald --test elf_glibc_ordering`
on x86-64 GNU/Linux. The extended upstream case, which builds 600 DSOs, is
available with `cargo test --locked -p bald --test elf_glibc_ordering -- --ignored`.
The extended case checks the DFS result. The original expected-failure mode
can stall in glibc's legacy sorter.

The fixture data is from glibc revision
[`04e750e7`](https://github.com/bminor/glibc/tree/04e750e75b73957cf1c791535a3f4319534a52fc/elf).
`ordering.txt` contains the cases in `dso-sort-tests-1.def` and the output of
`dso-sort-tests-all.py` for 2, 3 and 4 objects. `large-ordering.txt` contains
the extended case in `dso-sort-tests-2.def`. The dependency lists and expected
traces are materialized so running the ports requires no upstream checkout or
Python generator.

In each record, the first seven lines hold the case name, the executable's
ordered dependencies, loader operations, executable SONAME, the node whose
dependencies are permuted, and the expected traces for sort modes 1 and 2.
A blank header field represents an absent value. Module lines hold the name,
ordered link dependencies and call targets, separated by `|`. Each case ends
with a line containing `---`.
