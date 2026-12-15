# Final link snapshots

Freeze one Linux x86-64 ELF link for the test-time validator. The Rust
harness records the final linker's actual path, SHA-256 digest, working
directory, arguments, compiler protocol variables, every input lookup
including missing candidates, and the linked image. The lookup list includes
response files and external thin archive members. Preserve the printed
manifest digest separately from the directory.

```sh
cargo build --locked -p bald-validate
cargo build --locked --profile ci-test -p bald-validate-capture --example link_snapshot
snapshot=$PWD/target/ci-test/examples/link_snapshot
validator=$PWD/target/debug/bald-validate
ld=$PWD/target/debug/bald-elf

# Run in a test directory with the intended input files already present.
pin=$("$snapshot" run frozen "$ld" --no-incremental --build-id=none \
    -static --gc-sections -e _start -o app start.o -Lfirst -Lsecond -lprovider)
mv frozen moved
"$snapshot" replay moved "$pin"
"$validator" --replay-capture moved "$pin"
```

The example's `run` operation invokes the supplied linker once. Give the
absolute path with its intended basename, e.g. a symlink named `ld.bfd`
for GNU mode. The harness clears the child environment except for the
compiler protocol allowlist in [lib.rs](src/lib.rs). Use a new destination
and keep the link inputs unchanged through publication. It rechecks even
unsuccessful path lookups before writing the manifest. On Linux it also
watches input files and directory entries with inotify. Temporary symlink
changes, transient search hits, lost events or unavailable watches prevent
publication. Mount changes, remote filesystem updates and writes through
memory mappings can escape these checks.

For tests that require a particular incremental route, `run-edits` takes
the same arguments as `run`. It sets and records the fixed test setting
`BALD_INTERNAL_REPLACE_SPACING=0`, allowing replacement attempts after
slow or refused edits. Ordinary captures still clear this setting. The
setting affects scheduling only. Replay still checks the entire image.

For long histories on one filesystem, use
`"$snapshot" run-shared next moved "$ld" ...` with a trusted immutable
predecessor. Equal blobs share storage by hard link after a byte and digest
check. A changed input or output gets a separate file. Never modify a shared
blob in place, even for a negative control. Delete or move entire snapshot
directories independently and keep each manifest digest outside them.

If the linker reads the immutable blobs directly, reserve their hard
links in a private directory for each stage before linking begins.
Use `"$snapshot" run-prelinked staged prior "$ld" ...` to avoid changing
inode change times between links. The staging directory may contain only
regular input blobs named by digest. Publication checks their bytes and
length against the current observations and rejects unexpected entries.
It shares other matching blobs with the prior snapshot as usual. The
[Cargo edit harness](../../scripts/validator-corpus.md) uses this mode
with `--share-inputs`.

## Compiler-driven links

For transient objects, use a small wrapper at the point where the compiler
calls the linker. The following example assumes a prebuilt `entry.o`,
an absolute path to the snapshot example and a real linker symlink named
`ld.bfd` outside the wrapper directory.

```sh
mkdir shim
cat >shim/ld.bfd <<'END'
#!/bin/sh
exec "$SNAPSHOT" run "$DEST" "$REAL_LD" "$@" >"$DEST.pin"
END
chmod +x shim/ld.bfd
SNAPSHOT="$snapshot" DEST="$PWD/frozen" REAL_LD="$PWD/tools/ld.bfd" \
    gcc -B"$PWD/shim/" -fuse-ld=bfd -fno-use-linker-plugin -nostdlib -static \
    -Wl,--build-id=none,--no-incremental,--gc-sections,-e,_start \
    -o app entry.o -Lfirst -Lsecond -lprovider
"$validator" --replay-capture frozen "$(cat frozen.pin)"
```

Use a silent linker in these examples so stdout contains only the digest.
For a driver protocol record created with
[the existing capture shim](../../scripts/capture-linker-invocation.py),
use `"$snapshot" import frozen "$real" linker-123.json`. Set `real` to
the resolved executable path the shim actually passed as argv[0]. Import
requires the original output and every input and search path to remain
unchanged. It cannot certify what was present before import. Prefer `run`
when the compiler cleans up temporary objects.

## Limits

Only use trusted commands, records and independently obtained digest pins.
The manifest and its blobs may include private build data. Keep them out
of Git. A digest establishes integrity relative to that pin. It cannot
establish who supplied it or the behavior of the linker binary. Raw
filenames and response files are limited to the supported UTF-8 syntax.
Implicit, unresolved search paths, unknown switches and LTO plugins block
capture. The supported options are enumerated in
[the invocation parser](../bald-validate-invocation/src/options.rs).

Replay checks the manifest, all requested blobs and the exact search
sequence using the snapshot alone. Every lookup needs a `sha256` field.
An explicit `null` records a missing candidate. Repeated operands retain
their spelling and order. Redundant separators and `.` cannot give the
same path two different digests or make a previously missing file appear.
Replay leaves `..` intact because a symlink can change its meaning.
The driver digest identifies the original binary. Replay never runs it
or opens any original input.
`link_snapshot replay` reports capture integrity only. It also reports
any output switches supported only for inventory. Use
`bald-validate --replay-capture` for the separate semantic verdict.

## Rooted reproductions

For a trusted ELF reproduction with a response file named `rsp`, run
`"$snapshot" run "$dest" "$real" --no-incremental @rsp -o ../app` in the
reproduction directory. Use an unused relative output outside the inputs.
Expand nested response files against the original working directory,
before applying the last `--chroot` option. The checker rebases absolute
input paths, script references, thin members and output paths under this
root, retaining the runtime interpreter name. Relative paths stay relative
to the working directory. This option supplies no filesystem isolation.

The supported sysroot profile assumes direct directory ancestry. Symlinks
that change script ancestry need external evidence. Cases with conflicting
relative script sysroots and replay roots, or the GCC plugin prefix combined
with `--chroot`, remain unsupported.

For hosted links with explicit shared objects the validator checks the
literal runtime path and the requested `DT_RUNPATH` or `DT_RPATH` tag.
Use `-rpath` or `--rpath` with nonempty arguments. LLD preserves repetitions
and empty components within an argument, including a trailing colon.
LLD accepts `-rpath-link` and `--rpath-link` without searching for indirect
dependencies or adding those paths to the runtime string. GNU's indirect
dependency search remains unsupported. The GNU profile supports an initial
colon-separated list of nonempty entries followed by single paths,
suppressing duplicates on addition. The last `--enable-new-dtags`
or `--disable-new-dtags` controls the tag, defaulting to `DT_RUNPATH`.
This checks the loader contract recorded in the file. Library availability
and environment overrides at execution remain outside it.
