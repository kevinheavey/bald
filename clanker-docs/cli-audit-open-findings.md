# Open findings from the December 2026 CLI audit

Nine rounds of command-line audits (December 15–17, 2026) compared Bald's
option parsing and option-dependent behaviour with LLD 23, GNU ld 2.44, the
MinGW GNU ld and ld64.lld, by hand and with `bald-cli-audit` (see
[scripts/README.md](../scripts/README.md#cli-audit)). Every bug that was
fixed is in the Git history.
This page lists what was found and left: so a later audit does not
rediscover it, and so the policy questions sit in one place.

Each item was confirmed against the reference at the time. Some may have
changed since; check before acting. Fixing one is fine without asking:
argue from behaviour as `README.md` says, and delete the item here in the
same commit. Items marked *policy* need a decision about what Bald should be,
not only a fix.

## Links refused that the reference accepts

- `-m aarch64elf` or `-m armelf` with a shared library fails.
- i386 lld-link `/noentry` with a stdcall or fastcall `/entry:` fails with
  "undefined symbol": the entry name is not decorated.
- GNU `--subsystem=:6.2` is refused; GNU ld reads the missing number as 0.
- i386 `--image-base` above 4 GiB is refused. i386 `--stack`/`--heap` above
  4 GiB are refused too, where GNU ld and LLD truncate to 0.
- ld.lld `--rpath` with no value is an error; LLD only warns.
- GNU `-Trodata-segment=3` fails with an internal error about program-header
  counts; GNU ld warns and links.
- GNU `-N -pie` is refused even with a script whose `PHDRS` places the headers.
- A few bad ARM/AArch64 values (`--target2=bogus`) are refused where GNU ld
  complains and links.
- Mach-O `-dyld_env =x` is refused.
- `-T` script plus a `-b binary` input under `-r` is refused; GNU ld writes
  the raw bytes.
- Two reports naming the same file (`--why-extract` and a map) fail the link;
  LLD appends to the file. *Policy*: looks deliberate.

## Behaviour that differs silently

- GNU `INPUT(=lib/x.a)` with `--sysroot=$S` joins as a path (`$S/lib/x.a`);
  GNU ld joins the bytes (`$Slib/x.a`).
- lld-link and ld.lld MinGW never demangle undefined-symbol names, so
  `/demangle` does nothing. Fixing it changes wording in several tests.
- wasm-ld accepts unknown `-mllvm` options without bitcode, `-mllvm -O2`,
  and separate-value forms such as `--lto-O 2`; rejects `-0` for
  `--global-base`, `--table-base` and `--lto-O`; refuses `--threads` above
  4096. Mach-O also accepts unknown `-mllvm` options without bitcode.
- MinGW ignores `-plugin-opt=O4`.
- `--use-blx` does nothing.
- ld.lld mode accepts GNU-only `-m` emulation names.
- GNU PE mode accepts ELF-only options without a warning.
- The `LINK` environment variable (`LINK=/lib`) breaks the automatic `bald`
  driver. MSVC users often have `LINK` set.
- The automatic driver reads Mach-O `-undefined <unknown value>` as GNU `-u`.
- ld.lld mode places `.text` before read-only data by default; LLD 23 puts
  read-only data first. ld.lld mode never emits `.relro_padding`, adds no
  linker `.comment` when the inputs have none, and keeps an empty script
  `.bss` that LLD removes.
- GNU `-N` layouts place `.data` slightly differently from GNU ld (0x4002c0
  against 0x4002a8 in one fixture).
- GNU `-q` drops an empty `.note.GNU-stack`.
- ELF, both modes: COMDAT copies of one name, one thread-local and one not,
  link without a word; LLD and GNU ld report a TLS mismatch. The fix is to
  call `record_definition` before the `discarded_copy` return of
  `resolve_symbol` (`bald-resolve-walk`), which
  `verification/aeneas/SymbolStep.lean` follows step by step.
- ld.lld mode accepts `ASSERT(. != 0, ...)` before `SECTIONS`, `AT(nosuch)` and
  `AT(1/0)` under `-r`, `/DISCARD/ : { *(*) }`, and a third part in
  `--thinlto-prefix-replace=` with `--thinlto-index-only`; LLD refuses each.
  It does not warn about `-z force-ibt` on AArch64.
- GNU mode accepts a script holding only `INSERT AFTER .nosuch;`, a positional
  script whose `OUTPUT_ARCH` is another machine, forward references in
  `SUBALIGN(LOADADDR(.data))` and `.text ADDR(.text) :`, and `-T` of a file that
  an earlier `-T` script INCLUDEs; GNU ld refuses each.
- ARM `-r` zeroes the rebased addend of an R_ARM_ABS12 or R_ARM_BREL_ADJ; GNU ld
  keeps it.
- lld-link gives no "/machine is not specified" warning for a DLL made of a
  `.res` file and an import library it loads nothing from.
- wasm-ld mode reads only a shared library's interface, so it accepts a damaged
  data section or initializer there; wasm-ld refuses the file.
- Mach-O: a `.tbd` without `targets`, `archs` or `tbd-version`, and one with
  duplicate keys, is accepted; ld64.lld refuses it.
- `-r --orphan-handling=error` lists fewer orphans than the references (same
  exit status). `--print-gc-sections -r` does not list rela sections.
- SPARC64's maximum page size differs from LLD's.

## Build-system integration

- [Failed ELF links](compatibility.md#core-linking) can now write a dependency
  rule. The precise failure stage still matters. For example, GNU ld writes
  a rule on a failed linker-script `ASSERT` while Bald in GNU mode can leave
  the old rule in place. Multiple errors in different stages can also change
  whether a rule is written. LLD mode retains `./` in paths, lists thin-archive
  members, escapes spaces in targets and indents with two spaces where LLD
  uses one.
- ld.lld `--reproduce` writes nothing when a later option or script is
  invalid, which is when a reproducer is wanted. Needs a restructure.
- Mach-O `-dependency_info` uses absolute paths and is not written when the
  link fails.
- Mach-O map files list stubs under `[  0]` instead of their dylib (the
  dylib's export list is emptied before the map is written), and list dylibs
  after objects instead of in command-line order.
- ld64.lld `-object_path_lto` names ThinLTO objects `DIR/0.o`, where ld64.lld
  writes `DIR/<task>.arm64.lto.o`.
- `--print-dylib-search` drops lines silently when stdout fails.

## Diagnostics: wording, order and completeness

- Multi-line errors get the `bald:` prefix on their first line only.
- Several GNU warnings are worded differently: RWX segment, not-in-segment,
  textrel, `--warn-common` (and its "overriding smaller common" detail),
  cet-report, orphan, multiple definitions. Prefix order differs too.
- With `--as-needed`, undefined references lack GNU's "in function"
  location, and GNU's "DSO missing from command line" and "needed by ... not
  found" messages are missing.
- Under `--error-limit`, ELF and wasm undefined symbols are sorted by name
  (u1, u10, u11) where LLD keeps reference order (u1, u2, u3); warnings
  promoted by `--fatal-warnings` do not count toward the limit. Mach-O reports
  one undefined symbol only, so the limit has no effect there.
- Only the first missing input is reported (GNU, wasm-ld, lld-link). A code
  comment says this is deliberate.
- `-y` misses trace lines with `--wrap` or an unused `--as-needed` library.
- GNU mode lacks the notes that `--retain-symbols-file` overrides `-s`/`-S`
  and the "static version" hint after `-Bstatic -lX`; aarch64 undefined
  references name `$d` as the function.
- Mach-O: `-v` lists no search paths; no "cannot export hidden symbol" for
  `-hidden-l`; the `-application_extension` warning names the install name;
  only the first unmatched `-sub_library`/`-sub_umbrella` is reported; a
  wrong-architecture `-bundle_loader` is an error where a wrong-architecture
  dylib is not; the missing-entry message differs from ld64.lld's
  "undefined symbol: _start".
- lld-link `/time`, `/summary`, `/verbose`, ld.lld `--verbose` and some
  `--help`/`--version` combinations differ in wording or stream.
- ld.lld's `--symbol-ordering-file` warning lacks the file name.
- BTI and GCS report messages are worded differently from LLD.
- GNU `-V` lists no emulations, `-t` does not list implicit scripts such as
  `libc.so`, and `--print-sysroot` ignores a later `--sysroot`.

## Policy questions

- Triple-prefixed names (`aarch64-linux-gnu-ld.lld`) apply the triple's
  target; LLD ignores the prefix, and the error then mentions `-m` though none
  was given. An existing test expects Bald's behaviour.
- lld-only options with one dash in GNU mode (`-error-limit=1` is `-e
  rror-limit=1`, also `-color-diagnostics`, `-warn-backrefs`). GNU ld reads
  them the same way; a warning through `misread_long_option` in
  `bald-args-gnu-clusters` would help users.
- `--build-id=fast|tree|sha256`: GNU mode writes a note where GNU ld warns and
  ignores the style; ld.lld mode accepts `sha256`, which LLD rejects.
- `-mllvm -O<n>` sets the LTO level in lld-link, MinGW and Mach-O; tests
  assert it.
- `-rpath` writes DT_RUNPATH where the pinned GNU ld 2.44 writes DT_RPATH
  (distro GNU ld and LLD write RUNPATH). Undocumented in `compatibility.md`.
- `/machine:arm64x` is refused; `/machine:arm64ec` links plain EC images
  only (see the ARM64EC entry in `compatibility.md`).
- Bald follows Apple ld64 for options ld64.lld ignores (`-init`,
  `-stack_size`, `-commons`, `-pagezero_size`, `-image_base`); undocumented.
- A repeated `--retain-symbols-file` is accepted (GNU ld errors), and an
  unopenable map file fails the link (GNU ld warns).
- With `thinlto-index-only`, no empty output file is left behind.
- wasm-ld `-h` prints help: on the reviewed Bald-only list in
  `crates/bald-wasm-args/tests/llvm_inventory.rs`.
- GNU ld's own bugs Bald does not copy: `-w` hiding a fatal relocation error
  and exiting 0 with an output (like PR 32603); dropping an `INSERT BEFORE
  .text` section when `.text` is the first section of a `-T` script.
