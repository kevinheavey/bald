# Licences

Everything here is covered by the licence of the crate or package that it comes from.
`licenses.csv.gz` gives it for each one, as its `Cargo.toml` or its copyright file states it.
Compiled files come from the crate that a unit builds, the crates that it depends on, and the Rust
toolchain and base system below.

## Sources of compiled crates

The sources of all compiled crates are here as well, as crates.io publishes them: every crate's
archive is an `archive` object, with its licence texts. `licenses.csv.gz` has its hash, and
`objects.csv.gz` says for a hash where the object is. `corpus.py fetch --sources` gets them. In
[Bald](https://github.com/kevinheavey/bald), `scripts/rust-corpus/locks.txt` pins the crates that each
one depends on, and `corpus.py build` compiles them again with the toolchain that is here.

These crates are under the GPL, LGPL or AGPL without another choice. Their compiled code is in the
objects of the units that use them, and their sources are here in the same way:

| Crate | Licence |
| --- | --- |
@copyleft@

## Base system

The base system consists of unchanged Ubuntu 24.04 packages from `main` and `universe`, some of
them under the GPL or LGPL. `license_file` in `licenses.csv.gz` says which package has each one's
copyright file. Their sources are in [`rust/` of gentoo-linker-corpus-sources](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus-sources/tree/main/rust).
The Rust toolchain is the Rust project's own distribution, under MIT or Apache-2.0, with LLVM.

The copyright files of these packages state the terms in words of their own, so read the file:

| Package | Copyright file |
| --- | --- |
@unnamed@

## Left out

Crates whose licence is missing or does not allow redistribution are left out, with every unit
that needs one: `left-out.csv.gz` lists @left_out@ units and why each is not here.

## Licences of the crates

| Licence | Crates |
| --- | ---: |
@licences@
