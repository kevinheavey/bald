# vcpkg link corpus

Builds vcpkg ports on Windows with Microsoft's compiler, once with `link.exe` and once
with Bald, and compares what they made. See
[the findings](../../clanker-docs/vcpkg-corpus.md) for results.

```sh
gh workflow run vcpkg-corpus.yml -f ports='["pilot"]' -f triplets='["x64-dynamic"]'
```

Each entry of `ports` is one job. It has ports, or batches of `ports.toml`, between
spaces. `run.py` does the work of a job, and can be used by hand on a Windows
machine that is thrown away afterwards: it replaces every `link.exe` of Visual Studio.
An entry `probe:NAME` runs `probes/NAME.py` instead, a small experiment with the three linkers.

## How Bald gets the links

`shim.rs` takes the place of each `link.exe`, and the real one is renamed beside it. So
CMake, MSBuild, Meson, nmake and scripts all find it, whichever way they look. It reads
`shim.cfg` beside it, as vcpkg clears the environment.

- In the first build the shim runs `link.exe`. The build goes on with that output. Bald and
  the pinned lld-link then link the same inputs beside it.
- In the second build it runs only Bald. There is no way back to `link.exe`.

A question such as `link /version`, and the `lib`, `dumpbin` and `editbin` commands, which are
`link.exe` with an option, go to the real one.

A port fails as `not Bald` if the shim recorded no links in the second build, or if any
image there has a Rich header. Every image from `link.exe` has one and Bald writes
none. Images that came with the sources are the same in both builds, and are listed as
`prebuilt`. Before the first port, a small program shows that both checks work.

## What is compared

- Whether each link succeeds, those of configure scripts too.
- For each link and each installed file: headers, imports, exports and their ordinals, delayed
  imports, resources with versions and manifests, thread-locals, load configuration, import
  libraries, and the rules of `pe_verify.py`.
- What `dbghelp.dll` finds in the PDB: names, sizes, files and lines of all functions.
- Whether all DLLs load with all their exports, what tools print for `--version` and `--help`, and
  the result of `smoke/PORT.c` or `.cpp`.
- The port's own tests, for the ports in `suites.toml`. They are compiled once. After running them as
  `link.exe` linked them, every linked file is deleted, and only the links are done again with Bald.

A difference that lld-link shares is a note and not a fault.

## Running again

Results stay for 14 days as artifacts of the run. With `-f previous=RUN`, ports that passed
with the same Bald and tools are skipped.

With `-f capture=true`, the default, the inputs of every link are kept too. A later Bald can link them
again without compiling, and is compared with what `link.exe` made then:

```sh
gh workflow run vcpkg-corpus.yml -f ports='["pilot"]' -f previous=RUN -f replay=true
```

Microsoft's libraries are never kept, as artifacts are public. The machine that replays has
its own. Nor are objects of ports under the GPL, LGPL or MPL, or of ports that name no licence, also when
another port links them as a static library. For ports whose `vcpkg.json` has `"license": null`, `licences.toml` lists
those whose terms someone has read. An entry counts only for one version, the listed features and the SHA-256 of the
installed copyright file; otherwise the run's notes say what it found instead. `ports` and `triplets` must be those of the earlier run.

## The dataset

The recorded links are in [`vcpkg/` of the Gentoo linker corpus's
dataset](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/tree/main/vcpkg), where they do not expire.
`dataset.json` pins the revision that is used, and `--from DIR` names a local copy instead.

```sh
scripts/vcpkg-corpus/replay.py --bald target/release/bald-pe zlib curl     # all ports if none is named
gh workflow run vcpkg-replay.yml                                           # the same on Windows
```

`replay.py` needs Python 3.12 and `zstd`. It downloads what the chosen ports need to `$VCPKG_CORPUS` (default
`~/vcpkg-corpus`), checks each SHA-256, goes on where it was stopped, links again and compares with what `link.exe` and
LLD made on the original machine. `--triplet` chooses triplets.

- `--microsoft DIR` names Microsoft's libraries on Linux. With `--accept-microsoft-license`, xwin downloads them from
  Microsoft's servers: whoever passes the flag accepts Microsoft's licence. They must stay on that machine.
  Each file is compared with the version recorded. The links go on with another version, and each
  difference is marked so. A link that lacks a file is listed as not repeated. xwin has other builds of a few files:
  the Universal C Runtime mostly, of which `x64-static` links the code. Use `--lld` there.
- `--lld "$(scripts/reference_lld.py lld-link)"` links with LLD too, which must give what was recorded. If it does not, the
  machine is the cause and not Bald. If the link also has another version of Microsoft's libraries, Bald is then
  compared with what LLD makes here.
- `--wine` then also loads the release DLLs under Wine and starts the programs with `--version` and `--help`, those of
  Bald and those of LLD. It needs `wine` and `bwrap`, about 1 GB of disk for Wine's files, and works for x64 and x86. They see no network and none of your files.
  Debug builds need Microsoft's debug runtime and are not run.
- `--keep DIR` copies Bald's image, PDB and command of each link that differs, and reads them a second time (`facts.json`):
  other facts then mean that the first reading was the fault. `--repeat N` links each port N times. The workflow
  keeps them as the artifact `vcpkg-replay-different-TRIPLET`, and has `-f repeat=N`.
- Off Windows, `pdb_facts.py` reads PDBs in place of `dbghelp.dll`. It gives the same facts.

To add ports, capture them with the workflow, and then:

```sh
scripts/vcpkg-corpus/dataset.py collect               # captures that GitHub still has
scripts/vcpkg-corpus/dataset.py publish DIR           # the whole folder, locally
scripts/vcpkg-corpus/dataset.py check DIR
scripts/vcpkg-corpus/dataset.py publish DIR --upload  # public at once; needs a login of `hf`
```

- `collect` needs one run of `probe:system` with the triplets x64-dynamic and arm64-dynamic for each toolset. It lists the digests of all of Microsoft's libraries and of their
  members, by which `publish` and `check` know them.
- `publish` takes the newest whole capture of each port and triplet. Earlier packs stay, only the index files and texts of
  `vcpkg/` are written anew, and nothing outside `vcpkg/` is touched. `--upload` runs `check` first and pins the new revision; commit `dataset.json` then.
  A new port whose copyright text `licences.py` cannot find is left out, with the reason in `left-out.csv.gz`. A failed
  download, or a published port without its text, is an error.
- `check` reads every object: its hash and kind, Microsoft's files and members of archives, and the licences of the ports it was built from.
  It does not look for secrets or personal data, because GitHub's machines build everything from public sources and have none.
- `gh workflow run vcpkg-replay.yml -f captures=true -f reference=true` lets `link.exe` and LLD link the captures again
  and records their facts with the present `facts.py`. `collect` and `publish` take them. Captures from before
  2771524d8f need this: their PDB facts lack functions.

## Planning more ports

`plan.py --exclude PORT ...` prints ports that the pinned dataset does not have as values of the workflow's
`ports`, one run in each line. It needs Python 3.12 and starts nothing. It reads the pinned vcpkg's manifests and portfiles: free licences,
x64 Windows, and recipes that seem to build a DLL. Some still turn out to have only headers, or fail. `--jobs` sets the
jobs of each run, of six ports each. The workflow runs three jobs of a run at once.

## Isolation

Ports are untrusted. Their jobs have a read-only token that no step passes to them, no
secrets, and no cache that other jobs read. Everything runs on GitHub's machines.

### GitHub publisher

`vcpkg-publish.yml` follows finished captures dispatched from main, also those that failed because one of
their ports did: the links of the others are whole. A link that Bald refuses is not captured, so the dataset
does not have it: look for those in the run's results. The
first Linux job collects those artifacts and looks back through up to 50
successful captures for missing system inventories. It extends the current
Hugging Face dataset, runs the same checks as local publication, and passes
only the checked increment to a fresh runner. The second job uses the
`vcpkg-publish` environment on main. Set its `HF_TOKEN` environment secret
to a token with write access to the corpus dataset. Only the upload step
receives it. Windows jobs and the preparation job have no Hub credentials.

For earlier runs or a retry, dispatch **Publish vcpkg corpus** with one or
more space-separated capture run IDs. Manual dispatch defaults to checking
without publication. Enable **Publish after validation** to upload. If the
dataset changes during upload, rerun both jobs to start from the new state.
The publisher adds files under `vcpkg/` only. Existing packs are immutable.
The resulting `vcpkg-replay-pin` artifact contains the new `dataset.json`.
Update the Git replay pin separately when adopting that revision.
