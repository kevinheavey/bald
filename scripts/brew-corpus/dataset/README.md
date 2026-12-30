# macOS linker corpus

Replay **@links@ links** of @formulae@ popular C and C++ packages for macOS on Apple silicon with any
linker, without building the packages. [Homebrew](https://brew.sh) built them from source with Apple's
compiler and `ld`. Each link comes with its command, its inputs, and what Apple's `ld` made of them: headers,
load commands, sections, imports and exports.

| | |
| --- | ---: |
| Formulae | @formulae@ |
| Units (a formula in one configuration) | @units@ |
| Links | @links@ |
| Input files | @files@ |
| Stored and uncompressed size | @stored@ GB, @plain@ GB |

| Configuration | Units | Links | Links with DWARF in their inputs |
| --- | ---: | ---: | ---: |
@configs@

- `release` is what Homebrew's own recipe builds, with `-Os` for most.
- `debug` is the same recipe with `-O0 -g` in place of the recipe's levels, and with CMake's and Meson's debug build
  types where the recipe can be built with them (`build_type` in `units.jsonl.gz`). Only the formula itself is built so. The libraries of other formulae come from Homebrew's release packages.
  A build that does not use Homebrew's compiler wrapper can keep its own options: `debug_inputs` in
  `links.jsonl.gz` counts the inputs that have DWARF.

`llvm` was built without Homebrew, by the options of its recipe but for zstd, Z3 and Homebrew's patch, and with other
versions of Apple's tools. `tools` in `units.jsonl.gz` has the versions for each unit.

Each link here was repeated from these files alone, with the original directories gone, and gave the same facts.

## Use

On a Mac with Apple silicon, Python 3.12 or newer, `zstd`, the Command Line Tools and a checkout of
[Bald](https://github.com/kevinheavey/bald):

```bash
export HOMEBREW_CORPUS=/a/directory/with/space
scripts/brew-corpus/replay.py --apple --linker mine=/path/to/ld fmt curl     # all formulae if none is named
```

This downloads only what the chosen formulae need, checks the SHA-256 of each file, links everything again and lists what
differs. Inputs are put under a scratch directory, so nothing is written to `/opt/homebrew`. The checkout pins the
revision of this dataset. `--from DIR` reads a downloaded copy instead, and `dataset.py fetch` only downloads.

The inputs were compiled from public packages, but nobody has vouched for them. Do not run what you link from them on a
machine that matters.

## Apple's files are not here

Links need the SDK's `.tbd` files and Apple's compiler runtime, which may not be passed on. `apple.csv.gz` lists the @theirs@
files with their paths, versions and SHA-256. They come with the Command Line Tools. The links were made with:

@tools@

## Files

- `units.jsonl.gz`: a row for each unit: version, licence, tools, the number of the capture, the other formulae
  whose libraries it uses, and the hash of its full record.
- `links.jsonl.gz`: a row for each link, with its command.
- `objects.csv.gz`: where each object is: a tar file, the offset past the member's header, and
  the stored length. Each is stored as `<sha256>.zst`; the hash is that of the uncompressed contents.
- `apple.csv.gz`: what is needed of Apple's, and how many links need it.
- `licenses.jsonl.gz`, `left-out.csv.gz`: see [LICENSES.md](LICENSES.md).
- `data/pack-*.tar`: the objects. Later revisions add packs and keep the earlier ones.
- `SHA256SUMS`: the hashes of all these files.

A record is JSON. `links` holds each link's `arguments` (response files and `-filelist` are expanded), `cwd`, `env`, `files`
with a hash for each input's path, `system` with the paths of Apple's files, `debug` with the number of inputs that have
DWARF, and the facts of the result in `apple`. The programs and libraries that the links made are not here, unless
another link takes them in. A program is here only if a plugin was linked for it with `-bundle_loader`.
