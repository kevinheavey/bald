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

- i386 lld-link `/noentry` with a stdcall or fastcall `/entry:` fails with
  "undefined symbol": the entry name is not decorated. Left: the two options
  contradict each other.
- GNU `--subsystem=:6.2` is refused; GNU ld reads the missing number as 0.
  Left: Windows does not run an image of subsystem 0, and ld.lld refuses it.
- Mach-O `-dyld_env =x` is refused. Left: a variable without a name does
  nothing.

## Behaviour that differs silently

- wasm-ld accepts unknown `-mllvm` options without bitcode, `-mllvm -O2`,
  and separate-value forms such as `--lto-O 2`; rejects `-0` for
  `--global-base`, `--table-base` and `--lto-O`; refuses `--threads` above
  4096. Mach-O also accepts unknown `-mllvm` options without bitcode. Left:
  no build passes these, and without bitcode Bald loads no LLVM to ask.
- wasm-ld cuts a negative `--table-base`, or one past the last 32-bit index,
  to 32 bits; Bald refuses it. Left: `--table-base=-1` gives wasm-ld a module
  that fails to start as soon as the table holds a function.
- GNU PE mode accepts ELF-only options without a warning; MinGW GNU ld refuses
  them. Left: refusing would break links that work now.
- wasm-ld mode reads only a shared library's interface, so it accepts a damaged
  data section or initializer there; wasm-ld refuses the file. Left: nothing
  of those parts reaches the output.
- Mach-O: a `.tbd` without `targets`, `archs` or `tbd-version`, and one with
  duplicate keys, is accepted; ld64.lld refuses it. Left: only a hand-made
  file is like that.

## Build-system integration

- A failed ELF link with errors in different stages can write a dependency
  rule where the reference writes none, or the reverse.

## Diagnostics: wording, order and completeness

- Mach-O: no "cannot export hidden symbol" warning for a symbol of a
  `-hidden-l` library (the symbol stays hidden, as with ld64.lld); the
  `-application_extension` warning names only the install name; a
  wrong-architecture `-bundle_loader` is an error, where ld64.lld says
  nothing. Left: no output differs in the first two, and the error is the
  more useful answer in the last.
- lld-link `/time`, `/summary` and `/verbose` differ in wording or stream.
  Left: these are for people to read.

## Differences kept in the ELF drivers

Checked again against GNU ld 2.44 and LLD 23, and left for the reason given.

Links:

- `--target2=bogus` stays an error: GNU ld complains and then links with an
  arbitrary relocation.
- A `-T` script with only `-b binary` inputs under `-r` stays an error: GNU ld
  writes the inputs' raw bytes, which no later link can read as an object.
- `--use-blx` changes nothing. It only lets GNU ld use `blx` on ARMv5 and
  later; Bald's interworking thunks are correct without it.
- ld.lld mode accepts the GNU `-m` names (`shlelf`, `m68kelf`,
  `armelf_linux`) of targets that LLD lacks but Bald links.
- ld.lld mode accepts `/DISCARD/ : { *(*) }`, which many GNU scripts use. LLD
  refuses it because the pattern matches its own `.shstrtab`.
- ld.lld mode does not warn about `-z force-ibt` on AArch64, where it has no
  effect.
- GNU mode accepts a positional script whose `OUTPUT_ARCH` is another
  machine. GNU ld's "cannot represent machine" comes from being built for one
  target, and Bald is not.
- The automatic driver reads `-undefined bogus` as GNU's `-u bogus`, as it has
  not yet seen that the inputs are Mach-O. The link then fails and names
  `bogus`.

Layout:

- ld.lld mode places `.text` before read-only data, as GNU ld does, and has no
  `.relro_padding`: both would need a second default section order. It adds no
  `.comment` when no input has one; that section only names the linker.
- GNU `-q` drops an empty `.note.GNU-stack`. `PT_GNU_STACK` has its flags.

Reports:

- Undefined symbols, duplicates, `--warn-common`, text relocations,
  `-z cet-report` and orphans have Bald's own wording. Only the first line of
  an error has the prefix. The names, places and exit status agree.
- GNU mode reports only the first missing input. The link fails either way.
- `-r --orphan-handling=error` does not list `.group` sections, or LLD's
  `.symtab`, `.strtab` and `.shstrtab`. A group's members are orphans too, so
  the exit status is the same.
- `--print-gc-sections -r` in ld.lld mode omits `.eh_frame` and its
  relocations, and `-y` with `--wrap` omits LLD's `<internal>` references.
- Warnings that `--fatal-warnings` promotes do not count toward
  `--error-limit`.
- ld.lld `--verbose`, `--help` with `--version`, GNU `-V` without the list of
  emulations, `-t` without implicit scripts, and `--print-sysroot`, which
  prints the sysroot given before it, serve people rather than build tools.

## Decided: left as they are

These were open questions here. Each was looked at again, with the reason to
leave it.

- Dependency rules in LLD's mode keep `./` in paths, list the members of thin
  archives, escape spaces in targets and indent by two spaces. LLD removes
  the `./`, lists only the archive, leaves the target unescaped and indents by
  one. Make and Ninja read both spellings of a path as the same file. LLD's
  unescaped target names two targets, and its rule misses an edit to a member
  that the archive's own file does not show.
- Mach-O map files list all objects and then all dylibs, where ld64.lld keeps
  command-line order. Only the numbers differ, and each names the right file.
- Mach-O `-dependency_info` records absolute input paths, where ld64.lld
  repeats the command line's. A reader need not know the link's directory, and
  both name the same file.
- `-object_path_lto` names ThinLTO objects `DIR/0.o`, where ld64.lld writes
  `DIR/<task>.arm64.lto.o`. The image's debug map names the files, and nothing
  else should depend on them. ld64.lld's number counts a combined module that
  is empty in a pure ThinLTO link, and that Bald does not write.
- `--print-dylib-search` loses its lines without an error when standard output
  cannot be written. So does ld64.lld, which exits with status 0.
- Two reports naming the same file (`--why-extract` and a map) fail the link.
  LLD opens the file twice. If the map comes second it is appended, but with
  other pairs (a map and `--dependency-file`) the result depends on the order
  in which LLD writes them. Either way, whoever reads one report meets the
  other's text, so an error is more help.
- An input whose bytes change during the link, at the same or a greater
  length, can end the link with a panic (exit status 101) instead of an error.
  No output is published and no cache is written. To give an error, each
  reader would have to check or copy what it reads from a mapping, which
  every link would pay for. A shortened input is an error, as that needs only
  the fault handler.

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
