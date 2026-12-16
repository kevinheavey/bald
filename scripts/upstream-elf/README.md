# Upstream ELF programs

On Linux x86-64 install the packages in the [workflow](../../.github/workflows/upstream-elf.yml)
plus build-essential, pkg-config, curl, Python 3, Perl and xz-utils. From the repository root run

```sh
CARGO_PROFILE_DEV_DEBUG=0 cargo build --locked --no-default-features -p bald-elf
python3 scripts/upstream-elf/run.py target/debug/bald-elf
```

The runner verifies Debian source archives against `sources.sha256` on every use,
including cache hits. It uses separate, fresh trees for Bald and LLD. A Clang
linker wrapper records successful links so a compiler falling back to the
system linker cannot silently pass the program count. Tests use upstream
fixtures and expected outputs. Program counts describe links, not the number
of programs individually covered by tests.

Netpbm 11.10.02 must link 322 native utilities per linker. CI runs the stdin
and round-trip tests except the slower ps-*, bmp-quant and gif-quant cases.
At least 77 must pass. With `--full` (or the manual workflow input) at least
214 must pass. Both builds must report every selected test in order with
identical outcomes, including unavailable tests for optional features.
