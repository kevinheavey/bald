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
its own. Nor are objects of ports under the GPL, LGPL or MPL, or of ports that name no licence. `ports` and `triplets` must be those of the earlier run.

## Isolation

Ports are untrusted. Their jobs have a read-only token that no step passes to them, no
secrets, and no cache that other jobs read. Everything runs on GitHub's machines.
