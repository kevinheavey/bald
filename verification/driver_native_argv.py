"""Project the dev MIR preamble up to the arguments of ParserDriver::select.

Run python3 -B verification/driver_native_argv.py /path/to/aeneas --keep /tmp/argv
from this checkout. Trust rustc's normal edges, this translation, 64-bit Unix,
allocation and the standard operations (Vec collect pushes in yield order,
Option operations, string comparison, borrows and drops). The input is the
finite sequence yielded by the iterator. No proof about effects inside next,
the OS environment, errors, unwinding or the selector. All mutable references
are disjoint. The native loop's end_address and prepare_word are one external
call, never reached on the ordinary path. The name test is from args-types.
"""
import argparse
import os
from pathlib import Path
import re
import struct
import subprocess
import tempfile

from driver_eager_population import PathCheck, function
from proof_mir import ROOT, check, emit_mir


def item(mir, signature):
    found = re.findall("^" + signature + r" \{\n.*?^\}", mir, re.M | re.S)
    check(len(found) == 1, "expected one " + signature)
    return found[0]


def prepare(mir):
    impl = r"<impl at crates/bald-native-argv/src/lib.rs:\d+:\d+: \d+:\d+>::"
    header, = re.findall(r'^const HEADER: &str = const "([a-z-]+)";$', mir, re.M)
    p = PathCheck(item(mir, "const " + impl + r"prepare::promoted\[0\]: &Option<&str> ="))
    p.read("@lit = const HEADER; @s = &(*@lit); @v = Option::<&str>::Some(move @s); _0 = &@v; return;")
    p = PathCheck(item(mir, "fn " + impl + r"default\(\) -> Parse"))
    p.call("@active = <bool as std::default::Default>::default()")
    p.call("@tokens = <Vec<(usize, usize)> as std::default::Default>::default()")
    p.call("@used = <usize as std::default::Default>::default()")
    p.read("_0 = Parse { active: move @active, tokens: move @tokens, consumed: move @used }; return;")
    p = PathCheck(item(mir, "fn " + impl + r"prepare\(_1: &mut Vec<&str>\) -> Parse"),
                  locals_={"out": "_0", "argv": "_1"})
    p.call("@v = &(*@argv); @slice = <Vec<&str> as Deref>::deref(move @v)")
    p.call("@first = core::slice::<impl [&str]>::first(copy @slice)")
    p.call("@value = Option::<&&str>::copied(move @first)")
    p.call("@a = &@value; @b = const Parse::prepare::promoted[0]; "
           "@ne = <Option<&str> as PartialEq>::ne(move @a, move @b)")
    native, plain = p.read("switchInt(move @ne) -> [0: BB, otherwise: BB];")
    p.pc = plain
    p.call("@out = <Parse as std::default::Default>::default()")
    p.read("return;")
    p.pc = native
    index, = p.call("@removed = Vec::<&str>::remove(copy @argv, const NUM_usize)")
    p.call("@base = <Parse as std::default::Default>::default()")
    p.call("@state = Parse { active: const true, tokens: move (@base.1: std::vec::Vec<(usize, usize)>), "
           "consumed: copy (@base.2: usize) }; @it = <&mut Vec<&str> as IntoIterator>::into_iter(copy @argv)")
    p.go("@iter = move @it")
    loop = p.pc
    p.call("@ref = &mut @iter; @next = <std::slice::IterMut<'_, &str> as Iterator>::next(copy @ref)")
    done, step, invalid = p.read("@disc = discriminant(@next); switchInt(move @disc) -> "
                                 "[0: BB, 1: BB, otherwise: BB];")
    p.pc = invalid
    p.read("unreachable;")
    p.pc = done
    p.go("@out = move @state")
    p.read("return;")
    p.pc = step
    p.call("@text = move ((@next as Some).0: &mut &str); @parse = &mut @state; "
           "@raw = no_retag copy (*@text); @word = no_retag copy (*@text); @end = end_address(copy @word)")
    p.call("@new = Parse::prepare_word(move @parse, copy @raw, move @end)")
    p.go("(*@text) = copy @new")
    check(p.pc == loop, "missing IterMut back edge")
    return f'''def header := toStr "{header}"

def emptyParse : Parse := ⟨false, [], 0⟩

def prepare (word : Word) (xs : List Str) : Result (Parse × List Str) :=
  if xs.head? ≠ some header then ok (emptyParse, xs)
  else if {index} < xs.length then
    ok (visit word {{ emptyParse with active := true }} (xs.eraseIdx {index}))
  else fail .panic
'''


def environment(mir):
    # vars! emits the simple fieldless variants in declaration order.
    src = (ROOT / "crates/bald-env/src/lib.rs").read_text()
    check("pub enum Var { $($(#[doc = $doc])+ $variant,)+ }" in " ".join(src.split()), "Var discriminants")
    variants = src.split("\nvars! {\n")[1].split("\n}")[0]
    names = []
    for line in variants.splitlines():
        if line.strip() and not line.strip().startswith("//"):
            names.append(re.fullmatch(r'    (\w+) = "[^"]+",', line)[1])
    # rustc emits a second body for CTFE. Check the same lookup in both.
    bodies = re.findall(r"^fn <impl at [^\n]*>::name\(_1: Var\) -> &str \{\n.*?^\}", mir, re.M | re.S)
    check(bodies, "missing Var::name")
    for body in bodies:
        p = PathCheck(body)
        cases = ", ".join([f"{i}: BB" for i in range(len(names))] + ["otherwise: BB"])
        p.branch("@tag = discriminant(_1); switchInt(move @tag)", str(names.index("LdEmulation")), cases=cases)
        p.go('_0 = const "LDEMULATION"')
        p.read("return;")
    p = PathCheck(function(mir, "get_string"))
    p.call("@key = Var::name(copy _1)")
    p.call("@value = var::<&str>(move @key)")
    p.call("_0 = Result::<String, VarError>::ok(move @value)")
    p.read("return;")


def inner(mir):
    closure = function(mir, "parse_with_diagnostics_inner::{closure#0}")
    location = re.search(r"\{closure@[^}]+\}", closure.splitlines()[0])[0]
    c = PathCheck(closure)
    c.call("@key = LdEmulation; _0 = get_string(move @key)")
    c.read("return;")
    body = function(mir, "parse_with_diagnostics_inner")
    args = "par diagnostics argv program incremental pair link_info default_pe".split()
    p = PathCheck(body, locals_={n: f"_{i}" for i, n in enumerate(["out", *args])})
    for n in args:
        if n != "pair":
            check(f"debug {n} => {p.locals[n]};" in body, n)
    # Only the fresh boolean drop flags may precede the tuple destructuring.
    flags = re.match(r"(?:_\d+ = const false; )+", p.code["0"])[0]
    numbers = re.findall(r"_\d+", flags)
    check(len(set(numbers)) == len(numbers) and not set(numbers).intersection(p.locals.values()), "drop flags")
    p.locals.update({f"drop{i}": n for i, n in enumerate(numbers)})
    p.call(flags + "@drop0 = const true; @frontend = copy (@pair.0: ~); @target = move (@pair.1: ~); "
           "@r = &@link_info; @linking = Option::<(&mut bool, &mut Option<String>, "
           "&mut Option<RejectedElfInputs<'_>>)>::is_some(move @r)")
    p.emit("let linking := info.isSome")
    off, on, invalid = p.read("@tag = discriminant(@link_info); switchInt(move @tag) -> "
                              "[0: BB, 1: BB, otherwise: BB];")
    p.pc = invalid
    p.read("unreachable;")
    p.pc = off
    p.go("@a = Option::<&mut bool>::None; @b = Option::<&mut Option<String>>::None; "
         "@c = Option::<&mut Option<RejectedElfInputs<'_>>>::None; @slots = (move @a, move @b, move @c)")
    join = p.pc
    p.pc = on
    p.go("@x = move (((@link_info as Some).0: ~).0: &mut bool); "
         "@y = move (((@link_info as Some).0: ~).1: &mut std::option::Option<std::string::String>); "
         "@z = move (((@link_info as Some).0: ~).2: &mut ~); "
         "@probe = Option::<&mut bool>::Some(copy @x); @banner = Option::<&mut Option<String>>::Some(copy @y); "
         "@reject = Option::<&mut Option<RejectedElfInputs<'_>>>::Some(copy @z); "
         "@slots = (move @probe, move @banner, move @reject)")
    check(p.pc == join, "different link continuations")
    p.emit("let slots := match info with\n    | none => (none, none, none)\n"
           "    | some (x,y,z) => (some x, some y, some z)")
    p.call("@probe_wasm = move (@slots.0: ~); @link_banner = move (@slots.1: ~); "
           "@rejected = move (@slots.2: ~); @drop0 = const false; @it = move @argv; "
           "@vec = <I as Iterator>::collect::<Vec<&str>>(move @it)")
    p.emit("let vec := collect yielded")
    p.call("@borrow = &mut @vec; @native_argv = Parse::prepare(copy @borrow)")
    p.emit("let (native, changed) ← prepare word vec")
    p.call("@drop1 = const true; @bfd = Option::<&OsStr>::is_some_and::<for<'a> fn(&'a OsStr) -> bool "
           "{names_ld_bfd}>(copy @program, names_ld_bfd)")
    p.emit("let named ← core.option.Option.is_some_and P.Insts.CoreOpsFunctionFnOnceTupleShared0OsStrBool\n"
           "    program bald_args_spelling.names_ld_bfd")
    p.call(f"@maybe = core::bool::<impl bool>::then::<Option<String>, {location}>"
           f"(copy @bfd, const ZeroSized: {location})")
    p.emit('let (nested, reads) := if named then (some (env "LDEMULATION"), ["LDEMULATION"]) else (none, [])')
    p.call("@gnu_emulation = Option::<Option<String>>::flatten(move @maybe)")
    p.emit("let em := nested.join")
    p.call("@v = &@vec; @slice = <Vec<&str> as Deref>::deref(copy @v)")
    p.emit("if h : changed.length ≤ Usize.max then")
    p.call("@e = &@gnu_emulation; @em = Option::<String>::as_deref(move @e)")
    p.call("@selected = ParserDriver::select(copy @program, copy @slice, copy @default_pe, move @em)")
    for n in "linking probe_wasm link_banner rejected native_argv bfd gnu_emulation selected".split():
        check(f"debug {n} => {p.locals[n]};" in body, n)
    p.emit("  ok ⟨program, Slice.from changed h, defaultPe, em, named, reads, native, diagnostics,\n"
           "    linking, slots.1, slots.2.1, slots.2.2⟩\n  else fail .panic")
    return "\n".join(p.lines)


def options(mir):
    p = PathCheck(function(mir, "parse_with_diagnostics_and_program"),
                  locals_={k: f"_{i}" for i, k in enumerate(["out", "par", "diag", "it", "program"])})
    p.call("@flag = const false; @flag = const true; @xs = move @it; "
           "@hints = <Hints as std::default::Default>::default()")
    p.call("@front = Option::<InputFormat>::None; "
           "@target = bald_args_parse_macho::dylib_versions::Target::<'_>::Options; "
           "@pair = (move @front, move @target); "
           "@info = Option::<(&mut bool, &mut Option<String>, &mut Option<RejectedElfInputs<'_>>)>::None; "
           "@flag = const false; @result = parse_with_diagnostics_inner::<'_, I>(copy @par, copy @diag, "
           "move @xs, copy @program, move @hints, move @pair, move @info, const false)")
    return "inner word env diagnostics (none : LinkInfo Unit) yielded program false"


def link(mir):
    # Specialize to an explicit program. is_none is false, so args_os is
    # never evaluated. Target::for_link borrows a different slot.
    p = PathCheck(function(mir, "parse_link"),
                  locals_={k: f"_{i}" for i, k in enumerate(
                      ["out", "par", "diag", "it", "program", "hints", "link", "default_pe"])})
    p.call("@a = const false; @b = const false; @c = const false; @a = const true; "
           "@r = &@program; @absent = Option::<&OsStr>::is_none(move @r)")
    p.call("@maybe = core::bool::<impl bool>::then::<Option<OsString>, ~>(move @absent, const ZeroSized: ~)")
    p.call("@process = Option::<Option<OsString>>::flatten(move @maybe)")
    p.call("@borrow = &@process; @fallback = Option::<OsString>::as_deref(move @borrow)")
    p.call("@name = Option::<&OsStr>::or(copy @program, move @fallback)")
    p.call("@probe = const false; @a = const false; @c = const true; @xs = move @it; "
           "@front = copy ((*@link).1: ~); @f = &mut ((*@link).1: ~); @detect = bald_args_native::input_format as ~; "
           "@target = bald_args_parse_macho::dylib_versions::Target::<'_>::for_link(copy @f, move @detect, copy @par)")
    p.call("@pair = (move @front, move @target); @p = &mut @probe; @banner = &mut ((*@link).2: ~); "
           "@inputs = &mut ((*@link).0: ~); @slots = (copy @p, copy @banner, copy @inputs); "
           "@info = Option::<(&mut bool, &mut Option<String>, &mut Option<RejectedElfInputs<'_>>)>::Some(move @slots); "
           "@c = const false; @result = parse_with_diagnostics_inner::<'_, I>(copy @par, copy @diag, move @xs, "
           "copy @name, copy @hints, move @pair, move @info, copy @default_pe)")
    return "inner word env diagnostics (some (false, banner, rejected)) yielded (some program) defaultPe"


def project(args, native, env):
    environment(env)
    return f'''import DriverNativeArgvTypes

namespace LinkReference.Equivalence.DriverNativeArgv
open Aeneas Aeneas.Std Result bald_args_types

def collect (yielded : List Str) : List Str :=
  yielded.foldl (fun xs s => xs ++ [s]) []

def visit (word : Word) (p : Parse) : List Str → Parse × List Str
  | [] => (p, [])
  | x :: xs =>
    let (w, next) := word p x
    let (last, rest) := visit word next xs
    (last, w :: rest)

{prepare(native)}
variable {{σ δ ρ : Type}} [Foreign σ] [Calls σ]

def inner (word : Word) (env : String → Option Str) (diagnostics : δ) (info : LinkInfo ρ)
    (yielded : List Str) (program : Program) (defaultPe : Bool) : Result (Cut δ ρ) := do
{inner(args)}

def options (word : Word) (env : String → Option Str) (diagnostics : δ)
    (yielded : List Str) (program : Program) : Result (Cut δ Unit) :=
  {options(args)}

def link (word : Word) (env : String → Option Str) (diagnostics : δ)
    (yielded : List Str) (program : std.ffi.os_str.OsStr) (defaultPe : Bool)
    (banner : Option String) (rejected : ρ) : Result (Cut δ ρ) :=
  {link(args)}

end LinkReference.Equivalence.DriverNativeArgv
'''


def controls(args, native, env):
    changes = [
        (0, "Iterator>::collect::<Vec<&str>>", "Iterator>::rev"),
        (0, "Parse::prepare(", "Parse::other("),
        (0, "names_ld_bfd) ->", "names_ld_lld) ->"),
        (0, "_2 = LdEmulation;", "_2 = LdRunPath;"),
        (0, "copy _35, copy _8, move _37)", "copy _35, const true, move _37)"),
        (0, "move _11, const false)", "move _11, const true)"),
        (0, "_15 = const false;\n        _43 = const false;", "_15 = const true;\n        _43 = const false;"),
        (1, "<Option<&str> as PartialEq>::ne", "<Option<&str> as PartialEq>::eq"),
        (1, "Parse { active: const true,", "Parse { active: const false,"),
        (1, "(*_17) = copy _18;", "(*_17) = copy _21;"),
        (2, "= var::<&str>(move _3)", "= other::<&str>(move _3)"),
    ]
    for index, old, new in changes:
        files = [args, native, env]
        check(files[index].count(old) == 1, "stale mutation " + old)
        files[index] = files[index].replace(old, new)
        try:
            project(*files)
        except ValueError:
            continue
        raise ValueError("accepted " + new)
    print(f"{len(changes)} MIR substitutions rejected", flush=True)
    # This mutation passes the translator and must break the ordinary-path proof.
    before = 'const HEADER: &str = const "--bald-internal-native-argv";'
    check(native.count(before) == 1, "stale header")
    return project(args, native.replace(before, 'const HEADER: &str = const "-static";'), env)


MODULE = "DriverNativeArgv"
AUDITS = {"": "ordered raw ordinary handoff direct linkDirect",
          "Controls": "headerOnly writeBack inhabited changedEnvironment changedProgram"}


def compile_lean(directory, imports, suffix, negative=False):
    name = MODULE + suffix
    source = name + ".lean"
    if suffix != "Mir":
        (directory / source).write_bytes((ROOT / "verification/aeneas" / source).read_bytes())
    run = subprocess.run(["lean", "-DwarningAsError=true", "-o", name + ".olean", source], cwd=directory,
                         env=dict(os.environ, LEAN_PATH=os.pathsep.join([str(directory), *imports])),
                         text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (directory / (name + ".log")).write_text(run.stdout)
    if negative:
        check(run.returncode != 0 and "decide" in run.stdout and '"-static"' in run.stdout,
              "wrong header must fail ordinary:\n" + run.stdout)
        return
    print(run.stdout, end="", flush=True)
    run.check_returncode()
    for theorem in AUDITS.get(suffix, "").split():
        found = re.search(r"'LinkReference.Equivalence.DriverNativeArgv\." + theorem +
                          r"' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", run.stdout)
        check(found, "missing audit " + theorem)
        if found[1]:
            check({v.strip() for v in found[1].split(",")} <= {"propext", "Classical.choice", "Quot.sound"},
                  "unexpected axioms " + theorem)


def verify(base, fork):
    rust = subprocess.check_output(["rustc", "--version"], cwd=ROOT, text=True).strip()
    pin = re.search(r'channel = "(.*?)"', (ROOT / "rust-toolchain.toml").read_text())[1]
    check(rust.split()[1] == pin, rust)
    check(struct.calcsize("P") == 8 and not os.getenv("CARGO_BUILD_TARGET"), "use the native 64-bit host")
    print(rust, flush=True)
    subprocess.run([ROOT / "scripts/check-lean-version.sh"], check=True)
    refs = base / "refs"
    refs.mkdir()
    subprocess.run(["python3", "-B", "../scripts/compile-lean.py", "--deps", "DriverGnuDomainExamples"],
                   cwd=ROOT / "verification", env=dict(os.environ, LEAN_PATH=str(refs)), check=True)
    subprocess.run(["python3", "-B", "scripts/check-crates-aeneas.py", "--format", "args",
                    "--clean-only", "--keep", base / "ae", fork, "args-types"], cwd=ROOT, check=True)
    libs = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=fork / "backends/lean",
                                   text=True, env={k: v for k, v in os.environ.items() if k != "LEAN_PATH"}).strip()
    os.environ.pop("BALD_MIR_DIR", None)
    for mode, flag in [("checked", "true"), ("unchecked", "false")]:
        print(f"{mode}: overflow-checks={flag} debug-assertions={flag}", flush=True)
        os.environ.update(CARGO_PROFILE_DEV_OVERFLOW_CHECKS=flag, CARGO_PROFILE_DEV_DEBUG_ASSERTIONS=flag)
        directory = base / mode
        directory.mkdir()
        files = []
        for package in ["bald-args", "bald-native-argv", "bald-env"]:
            path = directory / (package + ".mir")
            emit_mir(package, path)
            files.append(path.read_text())
        ae = base / "ae/args"
        imports = [str(ae / mode / name / "clean") for name in ("args-types", "args-pe-gnu")]
        imports.extend([str(ae / "modules"), str(refs), libs])
        source = MODULE + "Mir.lean"
        (directory / source).write_text(project(*files))
        for suffix in ("Types", "Mir", *AUDITS):
            compile_lean(directory, imports, suffix)
        bad = directory / "mutation"
        bad.mkdir()
        (bad / source).write_text(controls(*files))
        compile_lean(bad, [str(directory), *imports], "Mir")
        compile_lean(bad, [str(directory), *imports], "", negative=True)
        print(f"{mode}: four modules, 11 audits and changed-header proof rejection passed", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fork", type=Path)
    parser.add_argument("--keep", type=Path)
    cli = parser.parse_args()
    if cli.keep:
        output = cli.keep.resolve()
        check(not output.is_relative_to(ROOT), "keep outputs outside the checkout")
        output.mkdir()
        verify(output, cli.fork.resolve())
    else:
        with tempfile.TemporaryDirectory() as tmp:
            verify(Path(tmp), cli.fork.resolve())
