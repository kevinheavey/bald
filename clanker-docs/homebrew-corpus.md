# Homebrew corpus

`scripts/brew-corpus` builds Homebrew formulae from source in isolated macOS
guests (see its `README.md`). This records the 50-formula pilot of 2026-12-23
and a run of 291 formulae that followed.

Guest: macOS 26.6.2, Apple clang 21, ld-1267, Command Line Tools without
Xcode, arm64. Dependencies came from bottles, so only the named formula was
linked by Bald in each guest.

## The pilot

| Run | Linker whose output was used | Built and passed `brew test` |
|---|---|---|
| capture | Apple's `ld` | 45 of 50 |
| bald (`022e3c547a`) | Bald | the same 45 |

The other five fail alike with both linkers. `blueutil` and `switchaudio-osx`
need Xcode. The tests of `curl`, `git` and `nim` use the network, which the
guest does not have.

The bald run made 2,120 links besides configure probes. The few that failed
fail with Apple's `ld` too, or are option queries.

The capture run compared about 5,500 links, 3,400 of them configure probes.
Its formulae were linked by several Bald commits, because the fixes below were
made during it. Two disagreements were faults in Bald:

- SQLite's configure links an executable with `-current_version` and
  `-compatibility_version`. Bald refused it, so SQLite was configured
  differently. Fixed.
- Redis's test modules call `ld` with no `-platform_version`. Bald refused
  all 48. Fixed: the first object gives the platform.

Bald also accepts `--help` and `--version`, which Apple's `ld` refuses.

## Differences in structure

`guest/check.py` compares segments, sections, load commands, imports, exports
and signatures. Most differences are deliberate or harmless: literal sections
keep their own names, `__stub_helper` and `dyld_stub_binder` are absent, an
empty `__DATA` is omitted, and Rust executables export fewer symbols.

Not yet settled:

- Apple's `ld` accepts, and Bald refuses: `-init` outside a dylib,
  `-undefined suppress` or `warning` without `-flat_namespace`,
  `-sub_library` and `-sub_umbrella` that match nothing, `-interposable`, and
  `-make_mergeable`. No formula used them.

## The larger run

On 2026-12-24 and 25, 291 formulae were built in `bald` mode: Bald's output
was used, then `brew test` ran. They were chosen for what the pilot lacks:
Swift and others that need Xcode, Haskell, OCaml, D, Zig, large C++ and Rust
programs, link-time optimisation, and projects that call `ld` themselves. Two
guests ran at once, with Xcode 26.1.1 and later 26.4.

272 built and passed, with several Bald commits, because failures were
rebuilt after each fix; those that had passed were not. Bald made about
17,000 links besides configure probes.

Three faults in Bald were found, all fixed:

- `unar`: `install_name_tool` found too little room after the load commands.
  Bald now leaves more header padding by default.
- `open-mpi`: with `-flat_namespace`, a dylib's missing dependency ended the
  link. Apple's `ld` goes on.
- `herdr`: `-all_load` also loaded clang's runtime library, which clashed with
  Zig's copy. Apple's `ld` passes over it (see `compatibility.md`).

The other 19, none of them traced to Bald:

| Formulae | Cause |
|---|---|
| `influxdb`, `gambit-scheme`, `graph-tool`, `librefang`, `agda` | still compiling after 90 minutes; linking took seconds in the first four |
| `aider`, `haskell-stack`, `hopenpgp-tools`, `mycli` | broken by newer dependencies; `mycli` fails alike with Apple's `ld` |
| `swiftly`, `baguette` | Swift 6.3.3 rejects the source, as does Xcode's older Swift |
| `apfel` | uses an SDK newer than Xcode 26.4's |
| `qrupdate`, `eccodes`, `lume`, `opencrabs`, `sing-box` | the source cannot be downloaded, or is not what the formula expects |
| `multiqc` | not in the guest's copy of the formula list |
| `curl-impersonate` | 9 of its 783 tests fail behind the guest's proxy |

Only `mycli` was also built with Apple's `ld`. For the others the cause was
read from the logs.

Link times for the largest ThinLTO links, in seconds, measured once each with
both linkers in the same guest while another guest was building. Apple's `ld`
always ran first, so Bald found the inputs already cached:

| Output | Apple's `ld` | Bald |
|---|---|---|
| `libz3.dylib` | 98 | 102 |
| `z3` | 96 | 100 |
| `cmake` | 124 | 97 |
| `ccmake` | 111 | 93 |
| `cpack` | 103 | 77 |
| `ctest` | 94 | 36 |

`bench.py` times captured links again with the linkers taking turns. It showed
two faults, both fixed: LTO kept functions that only dead native code used
(`redis-server` now has 4,514 text symbols against 4,512, and the same 378
exports), and Bald read every ThinLTO module three times (see `LTO.md`).

Most first failures came from the guest and not from the formula: hosts that
the proxy refused, tools that cannot use a proxy (`guest/direct.txt`), and
Metal tools that Homebrew's sandbox could not mount.

## The dataset

`scripts/brew-corpus/guests.py` records release and debug builds for the public dataset (see the
[README](../scripts/brew-corpus/README.md)). What was learnt while making it:

- Everything runs in the local guests. GitHub's hosted Apple silicon machines were tried first: on 2026-12-29 most
  jobs were dropped after 15 minutes without a machine.
- `ld`'s `-dependency_info` does not list the files of options such as `-exported_symbols_list`. The shim adds every file that the
  arguments name.
- A link can be repeated under another root: rewrite `-L`, `-F` and the paths of inputs, and pass `-syslibroot ROOT` before
  the SDK's, so that the install names of indirect dylibs are found too. Apple's `ld` and Bald both search each root.
- With `-O0 -g` forced in Homebrew's compiler wrapper, some recipes fail only because CMake's debug type renames the library
  (`libfmtd.a`). Those are built again with the release type and the same compiler options.
- Section sizes, imports, exports and load commands are the same when Apple's `ld` repeats a link, so they
  show whether a record is whole.
- A temporary failure to download a source must stop the packing. Counted as a missing licence, it left out a whole formula
  without a word: `orc`, while its server answered 503.

The run of 2026-12-29 covered 154 formulae in both configurations. `gdal` (its dependencies took too long to install) and
`libslirp` (its download has another checksum than Homebrew's) gave nothing, and `vim` did not build for debugging.
The published revision has 5,131 links of 135 formulae, 2,567 release and 2,564 debug. Linked again in a clean guest from the
published files, all have the recorded facts with Apple's `ld`. Bald (of 2026-12-26) made every link, and 258 differ, all in one
way: Apple's output imports `dyld_stub_binder` and Bald's does not. They are exactly the links with Apple's lazy binding, from
`-no_fixup_chains`. Section sizes, sections, load commands and segment protections are the linker's choice and were not compared.

### Growth to 9,795 links

On 2026-12-30 large C++ programs, plugins that name their host with `-bundle_loader` and LLVM were added. The published revision
`5dd615ed58` has 9,795 links of 248 formulae in 13.9 GB.

- A plugin's host is a program, which was refused as an input at first. It is kept now, and only for plugins that need it.
- LLVM was built on the Mac itself and not in a guest (`capture_here.py`), which its owner allowed for this package only. A guest's
  6 GB of memory and the time limit were too small. Its links need the Mac's own tools (ld-1230.1, SDK 26.1), so a guest does not repeat
  them exactly: use `replay.py --apple llvm` on the Mac.
- LLVM has 182 links in each configuration, release for all targets and debug for AArch64 and X86. Left out are links for Intel
  or universal output and six debug tools that took the Mac's zstd.
- `faiss` failed to build in both configurations. `fb303` and `proxygen` have no licence at the top of their sources. `pcl` lacks 19 links
  in each configuration because of the licences of libusb and Qt.
- A formula's version can change during a run, and then a table of versions made earlier silently leaves out what was built. Compare the
  number of links before and after packing.

The links added on that day were repeated from the public copy: 2,418 in guests and LLVM's 364 on the Mac. Apple's `ld` gives the
recorded facts for all. Bald (main of 2026-12-30) makes every link, and these differ:

| Links | Difference |
|---|---|
| 211 | only that `dyld_stub_binder` is not imported, as above |
| 203 of `vtk` | also: shared C++ symbols are recorded as coalesced weak definitions, where Apple's names a library |
| 14 plugins of `llvm` | imports that Apple's records as from this image, as in 108 links of `gauche` |
| 6 release programs of `llvm` | a few C++ symbols are exported by only one of the two |
| 2, `libLLVM-C` | Bald also lists the symbols that are exported again from `libLLVM` |

Only the first is known to be harmless. The causes of the others have not been looked into.

### Growth to 30,490 links

On 2026-12-31 and 2027-01-01 the rest of `plan.py`'s shortlist was captured in guests on one Mac, release and debug, in nine groups:
1,221 formulae, of which 974 gave links that may be published. The published revision `b4a5e2674c` has 30,490 links of 1,222 formulae
(15,175 release, 15,315 debug) in 22.6 GB. 30 formulae are there in only one configuration.

The other 247 (`left-out.csv.gz` has the reasons): 104 have no licence file at the top of their source, 36 debug builds had no debug
information, most of the rest take a library whose licence is not free (`gmp`, `libusb`, `xz`, `gettext`), and 25 were not built at all.
Of these, nine failed to build from source in both configurations: `sc-im`, `nextpnr-ice40`, `gcli`, `spin`, `bgpstream`,
`tcltls`, `bioawk`, `s-nail` and `openiked`, `pinocchio` takes more than an hour, and
the sources of `cdi`, `cdo`, `mmix`, `ptunnel`, `xlispstat`,
`magics`, `ecflow-ui`, `pmix`, `qttranslations`, `classads`, `tin`, `crf++`, `libvdpau`, `ngt` and `findent` could not be fetched, or had another checksum.

- A host that an allowed one redirects to is refused by the guest's proxy. `*.proxy.jsonl` names it; add it to `allow.txt` if it serves sources.
- A source's first address can be dead while Homebrew builds from a `mirror` of the recipe, which the API does not list. The check
  reads the recipe for it. Savannah redirects to a different mirror each time, so a fixed one is asked.
- A formula whose source the check cannot fetch is left out and named as `UNREACHED`; more than three stop the check.
- Homebrew's public-domain label was not taken as free, which had hidden 44 formulae.
- Each group had texts that looked like mail addresses by chance, or the guest's own account. The check shows the bytes around them:
  look at those before adding a rule or a `REVIEWED` text.

A sample from the public copy, 804 links of 59 of these formulae, was linked again in a guest. Apple's `ld` gives the recorded facts for all.
Bald (built 2026-12-26) makes every link, and 32 differ: 24 of `allegro` only in `dyld_stub_binder`, and 8 debug programs of `rnp`, which
with Apple's linker import one `std::allocator<...>::construct` as a coalesced weak definition and with Bald do not. The latter
is the copy that is kept of its caller: Bald took the first weak definition, which is hidden, and Apple's the visible one. Since 2027-01-02 Bald does as Apple's unless it is called `ld64.lld` ([rules](macho-link-claim.md#which-definition-a-name-has)), as the replay calls it. The other new links have only been repeated in the guests that captured them.
