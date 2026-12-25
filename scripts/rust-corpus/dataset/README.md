# Rust linker corpus

Replay the **@links@ links** of @crates@ popular Rust crates with any linker, without compiling
anything. Each link comes with its command, all its inputs and what the reference
linker made of it. The crates' own tests run with the linked programs, so a wrong link can
show as a failed test.

| | |
| --- | ---: |
| Crates | @crates@ |
| Units (a crate in one mode: debug, release, fat LTO, musl, incremental edits, ...) | @units@ |
| Links | @links@ |
| Test programs | @programs@ |
| Hours of compiling that a replay saves | @hours@ |
| Objects | @objects@ |
| Stored and uncompressed size | @stored@ GB, @plain@ GB |

## Use

On x86-64 Linux with `uv` (or Python 3.13), `zstd`, `bwrap` and `choom`, as an ordinary user, with a
checkout of [Bald](https://github.com/kevinheavey/bald):

```bash
export RUST_CORPUS=/a/directory/with/space
scripts/rust-corpus/corpus.py fetch ripgrep fd-find     # all crates if none is named
scripts/rust-corpus/corpus.py test --bald target/release/bald ripgrep fd-find
```

`fetch` downloads only what the chosen crates need, checks each object's SHA-256, and goes on
where it was stopped. The checkout pins the revision of this dataset. `--from DIR` reads a
downloaded copy instead. The base system and the Rust toolchain are in the dataset too.
`test` compares each file and each test with the reference linker's, and in the
`edit` mode it also relinks incrementally after edits. It runs crates' code in a sandbox
without network access. `scripts/rust-corpus/README.md` describes what is compared.

## Files

- `units.jsonl.gz`: a row for each unit, with the hashes of its full record and of the
  reference results.
- `links.jsonl.gz`: a row for each link, with its command, and the reference linker's exit code
  and output. `state` counts the edits before it.
- `objects.csv.gz`: where each object is: a tar file, the offset past the member's
  header, and the stored length. `file` and `record` objects are stored as `<sha256>.zst`, and `archive`
  objects (crates, Ubuntu packages, the toolchain) as they were published. The hash is always
  that of the uncompressed contents.
- `licenses.csv.gz`, `left-out.csv.gz`: see [LICENSES.md](LICENSES.md).
- `data/pack-*.tar`: the objects. Later revisions add packs and keep the earlier ones.
- `SHA256SUMS`: the hashes of all these files.

A record is JSON. `links` holds each link's `argv`, `cwd` and `files`, which gives a hash for each
input's path. `tests` holds how Cargo runs each test program.
