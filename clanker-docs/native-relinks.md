# Relinks on real systems

`scripts/verify-native-relinks.py` edits programs in C, C++, Rust, Objective-C
and Swift, compiles what changed with the platform's compilers, and links each
version three times: through Bald's cache, by Bald without one, and by the
platform's linker. All three must behave alike after every edit, and the
previous version must go on if it is still running. With `--debug`, LLDB or CDB
steps into functions from callers that did not change, and must report the same
functions, lines, locals and backtraces for the cached link as for a clean one.

```sh
python3 scripts/verify-native-relinks.py --bald target/debug/bald --debug
gh workflow run native-relinks.yml -f systems=macos -f options='--only ^c$ --edits 0'
```

| | Mac | Windows x64 and ARM64 | MinGW |
| --- | --- | --- | --- |
| Compilers | Clang, rustc, swiftc | `cl.exe`, rustc | GCC |
| Checks of the file | `codesign`, `dyld_info` | The loader | The loader |
| Debugger | LLDB | CDB | None: links that keep DWARF are always full |

The programs are in `scripts/native_relink_programs.py`. Each has knobs, such as the
length of a function or the size of a thread-local, and an edit is a new value for one.
MinGW also works from Linux, with Wine, which is how to try a change of the script.

The [relink fuzzers](../scripts/README.md#relink-fuzzing) make many more kinds of edits, but
compare files, and run their programs in emulators or Wine. This makes few edits, and
finds what depends on the system: signatures, locks on running files, compilers, debuggers.

## What it found

- An incremental Mach-O image with a constructor or a C++ static initializer kept no
  state for patches that move code, because its `__init_offsets` did not allow for them.
- A Mach-O patch took `___dso_handle`, which every object with a static destructor names,
  for a definition that had gone, and `__StaticInit`, where clang puts C++ initializers,
  for a new section, though a full link adds it to `__text`.
- A PE patch refused any replaced Rust codegen unit with a thread-local, for lack of a
  reserve that `.tls` never has.
- A null link on Windows failed if the program was running: it opened it for writing to
  set its time.
- A PE patch could not move a function compiled without `/Gy`, as the exception funclets
  (`.text$x`) of MSVC's CRT come after it.

Each of these linked in full instead, with a right result, except the null link, which
failed.

rustc passes `/OPT:REF` on Windows, which turns `/INCREMENTAL` off, as with link.exe: Rust
programs are patched only with `-Clink-arg=/opt:noref` as well. ARM64EC links are always full.

LTO through Xcode's libLTO crashed on Intel Macs for C++ with debug information:
`lto_codegen_dispose` uses freed memory, so Bald no longer calls it for a generator that
has linked modules.
