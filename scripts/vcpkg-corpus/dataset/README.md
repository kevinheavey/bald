# Windows linker corpus

Replay **@links@ links** of @ports@ popular C and C++ packages for Windows with any linker, without
building the packages. [vcpkg](https://github.com/microsoft/vcpkg) built them with
Microsoft's compiler and `link.exe`. Each link comes with its command, its inputs, and what
`link.exe` and lld-link made of them: headers, imports, exports, resources and what a
debugger finds in the PDB. So a new linker can be compared without `link.exe`.

| | |
| --- | ---: |
| Ports | @ports@ |
| Units (a port for one triplet) | @units@ |
| Links | @links@ |
| Input files | @files@ |
| Stored and uncompressed size | @stored@ GB, @plain@ GB |

| Triplet | Units | Links |
| --- | ---: | ---: |
@triplets@

## Use

With Python 3.12 or newer, `zstd`, and a checkout of [Bald](https://github.com/kevinheavey/bald):

```bash
export VCPKG_CORPUS=/a/directory/with/space
scripts/vcpkg-corpus/replay.py --bald target/release/bald-pe zlib curl     # all ports if none is named
```

This downloads only what the chosen ports need, checks the SHA-256 of each file, goes on
where it was stopped, links everything again and lists what differs from `link.exe`.
The checkout pins the revision of this dataset. `--from DIR` reads a downloaded copy instead,
and `dataset.py fetch` only downloads.

All ports take about 12 GB of disk on Linux: 4 GB for the store, 2.2 GB for Microsoft's libraries, and up to 6 GB for the
unpacked inputs of the links that run at once. The links with `/GL` objects (`x64-ltcg`) can only be repeated on Windows.

## Microsoft's libraries are not here

Almost all links need Microsoft's C and C++ runtime or the import libraries of the Windows SDK, which may
not be passed on. `microsoft.csv.gz` lists the @theirs@ files with their paths, versions and SHA-256.

- On Windows, the replay takes them from Visual Studio: toolset 14.44.35207 and Windows
  SDK 10.0.26100.0, which GitHub's machines have.
- On Linux, `--accept-microsoft-license` lets [xwin](https://github.com/Jake-Shadle/xwin) download
  them from Microsoft's servers. You accept Microsoft's licence with that flag. Nobody else can do it for you.

The replay compares the files with the list. A link that lacks one is not repeated and is listed so.
If a file has another version, the link is repeated, and each difference in its result says that the
libraries were other ones: code of the runtime, and so sizes, symbols and load configuration, can then differ
without a fault of the linker. `--lld` links with lld-link too, and shows whether
the machine gives the recorded results. `--wine` then runs what both made, in a sandbox.

## Files

- `units.jsonl.gz`: a row for each unit: version, licence, tools, the workflow run that built it,
  and the hash of its full record.
- `links.jsonl.gz`: a row for each link, with its command.
- `objects.csv.gz`: where each object is: a tar file, the offset past the member's header, and
  the stored length. Each is stored as `<sha256>.zst`; the hash is that of the uncompressed contents.
- `microsoft.csv.gz`: what is needed of Microsoft's, and how many links need it.
- `licenses.jsonl.gz`, `left-out.csv.gz`: see [LICENSES.md](LICENSES.md).
- `data/pack-*.tar`: the objects. Later revisions add packs and keep the earlier ones.
- `SHA256SUMS`: the hashes of all these files.

A record is JSON. `links` holds each link's `arguments` (response files are expanded), `cwd`, the variables
`LIB`, `LINK` and `_LINK_`, `files` with a hash for each input's path, `ltcg` if it has `/GL`
objects, which only Microsoft's compiler can finish, so that it can be linked again on Windows only, `system` with the paths
of Microsoft's files, and the facts of the results in `link` (from `link.exe`) and `lld`. Paths such as `D:\w` are
those of the machine that built the ports. The programs and DLLs themselves are not here, as they contain parts of
Microsoft's runtime.
