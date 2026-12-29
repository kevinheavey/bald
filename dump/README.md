Not for `main`. Compare the tables that Bald has when it writes a PE file with `Selected`, `Assigned`, `Collected` and `Finished`.

1. `cargo build --no-default-features -p bald-pe` here. With `BALD_DUMP=FILE` it prints, tab-separated: `O` objects (place, sections, symbols without
   auxiliary records, name), `S` sections (object, number, address), `T` targets of relocations (object, symbol, absolute, value, name), `I` import slots and `J` jumps
   (address, name), `B` base relocations (address, type) and `H` the bytes of the headers.
2. `cd verification && LEAN_PATH=OUT python3 ../scripts/compile-lean.py --deps --opt 2 PeLinkBaldReplay --exe PeLinkBaldReplay`. It needs `PeLinkRebase` and `PeLinkMeaningFind`.
3. Random links: `DUMP_DIR=... DUMP_BALD=.../bald-pe LEAN_PATH=OUT LLD_DIR=... BALD_DIR=... python3 dump/records.py COUNT FIRST_SEED`.
4. The corpus: a directory with links to `wrap.sh` called `ld.lld`, `lld-link`, `link` and `ld` as `BALD_DIR` of `verification/pe_link_programs.py`. Results are in `$DUMP_DIR/corpus.log`.

This branch of stream 147 also prints `P` places (object, section, output section, offset, folded, alignment, size), `U` output sections (number, size, alignment, address, whether it is not merged, name) and `C`
common symbols (output section, offset, size). `PeLinkPlacedReplay` compares them with what `Packed.placed` in PeLinkRoom assumes. `records.py` and `wrap.sh` call it.
