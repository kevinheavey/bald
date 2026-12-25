# Sources of the Rust linker corpus's base system

The [Rust linker corpus](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/tree/main/rust) has
unchanged binary packages of Ubuntu 24.04. These are their source packages, as Ubuntu published them.
`packages.csv` gives the source package of each binary package and its directory in `sources/`.
Each package's licences are in its `debian/copyright`. `SHA256SUMS` has the hashes of all files.

The sources of the corpus's Rust crates are in the corpus itself.
