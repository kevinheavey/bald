# Homebrew link corpus

Builds Homebrew formulae from source in disposable macOS guests and collects
every link. See `clanker-docs/homebrew-corpus.md` for results.

## Modes

- `capture`: the build uses Apple's `ld`. Bald links the same inputs beside
  it, and `guest/check.py` compares the two outputs' structure.
- `bald`: the build uses Bald's output, and Apple's `ld` does not run for
  links. `brew test` then runs the programs.

Dependencies come from Homebrew's bottles, so they were linked by Apple's `ld`.

## Isolation

Formula code and everything it produces is untrusted.

- Each formula gets a fresh copy-on-write clone of a golden guest, deleted
  afterwards. No credentials are put in a guest.
- The guest's network card is a socket pair whose other end is discarded
  (`vm.py`). It cannot reach the host, the LAN or the internet, even as root.
- Downloads go through `proxy.py` over vsock. The host opens the connections;
  the guest cannot. Only ports 80 and 443 of the hosts in `allow.txt`, and of
  the formula's own source URLs, are allowed, and only at public addresses.
- The one shared folder is read-only.
- The host stores result archives without unpacking them and reads only the
  size-capped JSON files. Examine captured objects and binaries in a guest.

The remaining risks are a flaw in Virtualization.framework, and data sent to
an allowed host.

## Setup

Needs Apple silicon and about 100 GB. Everything is kept in `$BREW_CORPUS`
(default `~/brew-corpus`).

1. Unpack [Tart](https://github.com/openai/tart) 2.43 under `dl/tart/x`, or
   set `TART`. Nothing is installed on the host.
2. Clone a `macos-tahoe-base` image, by digest, to a guest called `golden`.
3. Boot it with `vm.py run golden --share DIR`, where `DIR/guest` is a copy of
   `guest/`, and run `guest/provision.sh` in it with `vm.py exec`. This puts
   the linker shim in place of the Command Line Tools' `ld`.
   For formulae that need Xcode, first enlarge the disk (`tart set golden
   --disk-size 100`, then `diskutil apfs resizeContainer` in the guest). Put
   `tar -czf` of a licensed Xcode.app in `DIR` and unpack it to
   `/Applications` in the guest: a plain copy through the share loses symbolic
   links. `provision.sh` accepts its licence and installs the shim there too.
   Xcode is selected only for the formulae that ask for it.
   `run.py --clt` keeps the Command Line Tools selected for those too, which
   helps when their Swift is newer than Xcode's. For formulae with Metal
   shaders, run `provision.sh` with `METAL=1` and the proxy, with
   `gdmf.apple.com`, `mesu.apple.com`, `devimages-cdn.apple.com` and
   `updates.cdn-apple.com` allowed and the system proxy set as in `build.sh`.
   Restart the guest afterwards, and check that `xcrun metal --version` works.
   Formulae whose tools cannot use a proxy (Zig, Node's `fetch`) go into
   `guest/direct.txt` with the hosts they need, which `allow.txt` must allow too.
4. Download `https://formulae.brew.sh/api/formula.json`.

## Running

```sh
./run.py --bald target/release/bald --results DIR --formulae formula.json lz4 redis
./report.sh DIR/capture lz4 redis
./run.py --mode bald --bald target/release/bald --results DIR --formulae formula.json lz4 redis
```

A formula with a `done.json` is skipped, so delete its directory to run it
again. `--core` names a homebrew-core checkout, which is read as text for the
hosts of resources and patches; the API leaves them out. Use `caffeinate -i`
for a long run, and `--jobs 2` if memory allows: much of a formula's time is
downloads and tests that leave the cores idle. The run stops below 20 GB
free (exit 75), and a guest is stopped below 12 GB.
A `brew test` that uses the network usually fails, with either linker.

## Timing captured links

```sh
./bench.py --golden IMAGE --out FILE.jsonl --bald new=target/release/bald --mold MOLD redis=DIR/capture/redis/links.tar.gz
```

The linkers take turns to go first, in one guest without a network. `--match`
picks links by output. Only JSON comes back. A link whose inputs include a file
the capture leaves out, such as an `-exported_symbols_list`, fails with every
linker.
