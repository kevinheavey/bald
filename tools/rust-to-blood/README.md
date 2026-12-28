# rust-to-blood

Translates Bald's crates to [Blood](https://github.com/anomalyco/blood).
[DESIGN.md](DESIGN.md) explains how and why. It is not part of Bald's build.

```sh
blood --version                              # 0.0.25
./check.py bald-elf-relr                     # translate, build, compare all tests
./bench.py bald-elf-relr relr 8-dense,100    # same output? how fast?
./check.py $(./leaf_crates.py | cut -f1)     # every plain leaf crate
```

The output is in `out/CRATE`: `src/lib.blood` is the crate, `src/rs.blood`
the runtime and `src/main.blood` runs a test or benchmark by name. A construct
that is not supported is reported with its file and line, and the crate fails.
