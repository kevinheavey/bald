# Checking an LLVM LTO link

Check what the linker tells the compiler in an x86-64 Linux link. Derive the
prevailing functions from the ordered inputs and compare each decision
with LLVM's resolution transcript.

This does not read the executable. To check it too, compare it
[in Lean](../../clanker-docs/system-link.md#comparing-other-linkers) with a link of the
compiler's objects. [This test](../../verification/system_link_compare_lto.py) does so for GCC and
Clang, and the [minigzip test](#rebuild-minigzip-with-a-different-thinlto-import) for its own links.

The **compiler remains trusted** for function bodies, optimizations, which
eligible functions to import, and generated instructions. A successful
result makes no claim that code generation was correct. A matching stale
compiler object and image could agree with each other. Use fresh directories
and keep the inputs unchanged for each complete link.

## Capture a hosted Clang PIE

Build the examples with `cargo build --locked -p bald-validate-lto --examples`.
Use a current LTO-enabled Bald and LLVMgold matching Clang. Set
`BALD_INTERNAL_TEST_LTO_LINKER` to the absolute path of that Bald binary.
From the repository root, the following creates a separate compiler shim
that records the real link before any temporary files disappear.

```sh
export CAPTURE="$PWD/target/debug/examples/capture_lto"
work="$(mktemp -d)"
cd "$work"
mkdir shim tools
ln -s "$BALD_INTERNAL_TEST_LTO_LINKER" tools/ld.lld
export REAL="$PWD/tools/ld.lld"
cat > shim/ld.lld <<'SH'
#!/bin/sh
exec "$CAPTURE" run frozen "$REAL" "$@" >pin
SH
chmod +x shim/ld.lld

echo 'extern int putchar(int), native(int), scale(int);
int main(void) { int x = native(scale(7)); putchar(x); return x != 65; }' > main.c
echo '__attribute__((weak)) int native(int x) { return x; }
int scale(int x) { return x*3; }' > scale.c
echo 'int native(int x) { return x+44; }' > native.c
clang -O2 -c -flto=thin main.c scale.c
clang -O2 -c native.c
clang -B"$PWD/shim" -fuse-ld=lld -flto=thin -pie \
  -Wl,--no-incremental,--no-fork,--save-temps \
  native.o main.o scale.o -o app
./app
"$CAPTURE" replay frozen "$(cat pin)"
```

The program prints `A`. Keep the digest in `pin` separately from the
snapshot. For full LTO use `full` instead of `thin` on both compiler
commands. For the GNU flavor change both `ld.lld` and `-fuse-ld=lld` to
their `bfd` equivalents. Use a fresh directory for each variant.

Only `run` launches a linker. It forwards the optional LLVM discovery
settings `BALD_LLVM_PLUGIN` and `LD_LIBRARY_PATH`. Explicit LLVMgold
paths, ordered input observations, auxiliary compiler outputs and the
executable are pinned. The driver digest identifies the binary. Automatic
toolchain discovery and shared runtime libraries remain trusted. Replay
derives the lookup sequence again without consulting the build tree.

This profile accepts a contiguous run of directly named bitcode `.o` files
in the working directory. Clang must pass the x86-64 plugin settings and
`--save-temps`. ThinLTO requires the post-import files. Ordinary native
objects can precede or follow the modules. Strong native definitions may
override weak IR definitions. External IR calls must survive in generated
code. The profile excludes
native archive extraction, additional plugin-claimable objects, response files,
section GC, ICF, incremental links and shared-library outputs.

### A bitcode archive

Indexed GNU archives of bitcode can immediately follow the
direct modules. In a fresh directory, repeat the shim setup above and
use these inputs. The program again prints `A`.

```sh
echo 'extern int putchar(int), scale(int);
int main(void) { int x = scale(7); putchar(x); return x != 65; }' > main.c
echo 'extern int add(int); int scale(int x) { return add(x*3); }' > scale.c
echo 'int add(int x) { return x+44; }' > add.c
echo 'int unused(int x) { return x+3; }' > unused.c
clang -O2 -c -flto=thin main.c scale.c add.c unused.c
llvm-ar rcs lib.a add.o unused.o scale.o
clang -B"$PWD/shim" -fuse-ld=lld -flto=thin -pie \
  -Wl,--no-incremental,--no-fork,--save-temps,--build-id=0x1234abcd \
  main.o lib.a -o app
./app
"$CAPTURE" replay frozen "$(cat pin)"
```

The [bitcode reader](../bald-validate-bitcode/src/archive.rs) checks
every member's symbol declarations against the archive index, including
the unused member. The initial reference to `scale` selects `scale.o`.
That introduces a reference to `add`, selecting the earlier `add.o`.
Both the resolution transcript and the captured backend order must
match. LLD's archive member identities include the physical header
offset. The GNU driver numbers ThinLTO backend outputs in module order.

Use unique simple member names, bare archive filenames in the working
directory, one LLVM producer and unchanged input switches. Cross-archive
demand must proceed in command order. Before the bitcode run only
direct native objects are supported. Each extraction step must demand a
single member. Duplicate providers, native references or definitions of
archive exports, thin archives, groups and whole-archive selection are
outside this profile.

## Check a static bundle

Use a native object defining `_start` followed by ordered direct bitcode
objects. For a Bald `ld.lld` link with `-o app --save-temps`, run in the
same directory using the example binary built above.

```sh
/path/to/verify_lto --check-imports thin app entry.o a.o b.o
/path/to/verify_lto full app entry.o a.o b.o
```

The example reads `app.resolution.txt` and either `app.lto.o` or
`app.lto.a.o` and `app.lto.b.o`. For ThinLTO, `--check-imports` adds
`a.o.3.import.bc` and `b.o.3.import.bc`. Without it no import identities
are claimed. Select `--reference-lld18` for LLVM 18 LLD's different
nonprevailing flags. This direct mode trusts the association of the supplied files.

## Coverage and tests

The reader accepts LLVM single-module bitcode with v3 IR symbol tables,
ordinary default-visible functions and strong or weak definitions. It
checks source and target identity, summary kind, declaration linkage,
ordered module names and the exact `p`, `l` and `x` resolution flags.
Post-import checks match `available_externally` functions to prevailing
definitions in other modules. A newly introduced symbol must be reachable
from original declarations through imported functions whose source modules
have a single definition. The check establishes module-level eligibility.
Call edges, bodies and optimization decisions remain trusted. ThinLTO also
checks backend ownership. Full LTO emits one combined object.

```sh
cargo test --locked -p bald-validate-lto
export BALD_INTERNAL_TEST_LTO_LINKER="$PWD/target/release/bald-elf"
export BALD_INTERNAL_TEST_LTO_CAPTURE="$PWD/target/debug/examples/capture_lto"
cargo test --locked -p bald-validate-lto
cargo test --locked -p bald-validate-lto --test hosted -- --ignored
```

The first run defaults to LLVM 18 LLD. Use matched Clang, LLD and
`llvm-dis` tools. The Bald runs require [LTO support](../../clanker-docs/LTO.md).
Tests change a function body and move the prevailing definition between
modules while leaving the importer unchanged. They reject stale resolutions,
misplaced backend definitions and changed post-import snapshots. Hosted tests also execute the output, remove the build
tree, replay the snapshot and check that a changed compiler blob fails.

## Rebuild minigzip with a different ThinLTO import

Use the [pinned zlib 1.3.1 archive](../../scripts/verify-validator-minigzip.py),
an LTO-enabled Bald, and Clang with matching LLVMgold. Build the capture
example above and the [Lean checker](../../clanker-docs/link-capture.md), and supply an unused destination.

```sh
python3 scripts/verify-validator-thinlto.py \
  --linker "$BALD_INTERNAL_TEST_LTO_LINKER" \
  --capture "$BALD_INTERNAL_TEST_LTO_CAPTURE" \
  --validator "$OUT/LinkReferenceCaptureMain" \
  --zlib "$ZLIB_ARCHIVE" --destination /tmp/minigzip-thin
```

The harness extracts gzip's initial compression strategy into three
ThinLTO modules. It changes one cross-module call from fixed coding to
Huffman-only coding and back. It links the ordinary native zlib objects
directly. Every stage runs minigzip in both directions and checks the
stream independently with Python gzip. It also compares minigzip with a link of the
compiler's objects, and expects the first object from before the edit to be rejected. The command line, driver and
other input digests must remain fixed. The final manifest must match
the initial one exactly.

After removing the build tree, replay checks all three full GNU links.
Freshly sealed variants of the edited capture substitute the original
resolution transcript and post-import module
one at a time. Each must yield a semantic contradiction. The harness
writes the capture pins and results to `results.json`. With `--archive thin`,
a cache hit must match a previous miss for the same compiler, ordered IR
dependencies and backend object. The retained import digest is also
compared with the fresh import dump. The compiler remains trusted for
the implementation of imported functions.
