"""Verify the GNU cut of parse_with_diagnostics_inner through parse_options.

python3 verification/driver_command_init.py --keep OUT PATH_TO_AENEAS

Trust pinned rustc dev MIR, Charon/Aeneas, these normal-path projections,
Rust library moves, borrowing, deref, Option, Try and empty Vec semantics.
None means outside the projected path. No claim about unwind, allocation
failure, selector/argv preparation, environment capture or parser execution.
It compiles DriverCommandInit and DriverCommandInit{Words,Chroot,Slash,Emulation,Types,Controls}.
"""
import argparse
import os
from pathlib import Path
import re
import struct
import subprocess
import tempfile

import driver_command_init_chroot as chroot
import driver_command_init_emulation as emulation
import driver_command_init_slash as slash
from driver_eager_population import PathCheck, function
from proof_mir import ROOT, check, emit_mir


CALLER = "parse_with_diagnostics_inner"
PACKAGES = ("args", "driver-options", "chroot", "args-parse-macho", "args-pe-options", "args-spelling")


def declarations():
    def source(package, name="lib"):
        text = (ROOT / f"crates/bald-{package}/src/{name}.rs").read_text()
        return " ".join(re.sub(r"//[^\n]*", "", text).split())

    check("pub enum Driver { Native, Gnu, Ld, GnuPe, Elf, Macho, Coff, Mingw, }" in
          source("driver-options"), "Driver discriminants")
    check("pub enum Target<'a> { Options, Inputs(&'a mut Option<InputFormat>, Detector<'a>), Macho, }"
          in source("args-parse-macho", "dylib_versions"), "Target discriminants")
    check("pub struct Hints { pub requested: Option<bool>," in source("args-incremental"), "Hints.0")
    check("pub fn parse_options<'arg>( (diagnostics, unknown): (&Diagnostics, &mut Vec<anyhow::Error>), "
          "(chroot, mut pe_flags, selected): (Option<PathBuf>, slash::Flags, bald_args_pe_gnu::ParserDriver), "
          "native_argv: bald_native_argv::Parse, script_remap: Option<bald_args_elf::InputRemap>, "
          "requested_incremental: Option<bool>, rejected: Option<&mut Option<bald_args_native::rejected::RejectedElfInputs<'arg>>>, "
          "(words, target, program): (&[&'arg str], Target<'_>, Option<&std::ffi::OsStr>), ) -> Result<OptionsOutcome<'arg>>"
          in source("args-parser"), "parse_options signature")


def method(mir, suffix):
    names = re.findall(r"^fn ([^\n]+::" + suffix + r")\(", mir, re.M)
    check(len(names) == 1, suffix)
    return PathCheck(function(mir, names[0]))


def warnings(mir):
    # The GNU grammar has discriminant one and takes the otherwise edge.
    p = method(mir, "llvm")
    *yes, p.pc = p.read("@d = discriminant(_1); switchInt(move @d) -> "
                      "[4: BB, 5: BB, 6: BB, 7: BB, otherwise: BB];")
    check(len(set(yes)) == 1 and p.pc not in yes, "LLVM edge")
    p.go("_0 = const false")
    p.read("return;")
    p = PathCheck(function(mir, "warning_controls"))
    p.branch("switchInt(copy _3)", "0", "lld")
    p.call("@llvm = Driver::llvm(copy _2)")
    p.emit("let .Gnu := driver | none")
    p.emit("let llvm := false")
    p.branch("switchInt(move @llvm)", "0", "llvm")
    p.go("@absent = Option::<bool>::None; _0 = (move @absent, const false)")
    p.read("return;")
    p.emit("return (none, false)")
    return ["def warningControls (_words : List String) (driver : Driver) (lld : Bool) :",
            "    Option (Option Bool × Bool) := do", *p.lines]


def target(mir):
    p = method(mir, "for_driver")
    opts, inputs, macho, _ = p.read("@tag = discriminant(_1); switchInt(move @tag) -> "
                                   "[0: BB, 1: BB, 2: BB, otherwise: BB];")
    p.pc = inputs
    p.call("@driver = &_2; @native = const dylib_versions::Target::<'_>::for_driver::promoted[0]; "
           "@ne = <Driver as PartialEq>::ne(move @driver, move @native)")
    check(re.search(r"^const dylib_versions::<impl at [^\n]+>::for_driver::promoted\[0\]: &Driver = \{"
                    r"[^{}]+bb0: \{\s*_1 = bald_driver_options::Driver::Native;\s*_0 = &_1;\s*return;\s*\}", mir, re.M),
          "Target::for_driver Native constant")
    same, p.pc = p.read("switchInt(move @ne) -> [0: BB, otherwise: BB];")
    p.go("_0 = Target::<'_>::Options")
    end = p.pc
    p.read("return;")
    for pc in (opts, macho, same):
        p.pc = pc
        p.go("@original = move _1")
        p.go("_0 = move @original")
        check(p.pc == end, "target return")
    return ["def forDriver (target : Target) (driver : Driver) : Target :=",
            "  match target, driver with", "  | .inputs, .Native => target",
            "  | .inputs, _ => .options", "  | _, _ => target"]


def caller(mir):
    body = function(mir, CALLER)
    # Debug bindings name live values at this cut (including both argv
    # locals and both gnu_emulation locals). Anchor the cut to the normal
    # successor of the configured-name map, before is_pe.
    labels = dict(re.findall(r"debug (\w+) => (_\d+);", body.split("debug pe_gnu")[0]))
    fields = {"diag": "diagnostics", "program": "program", "hints": "incremental",
              "defaultPe": "default_pe", "target": "target", "rejected": "rejected",
              "words": "argv", "native": "native_argv", "selected": "selected", "configured": "gnu_emulation"}
    start = re.findall(r"^        " + labels["gnu_emulation"] +
                       r" = Option::<&str>::map::<&str, [^\n]+ -> \[return: bb(\d+), unwind", body, re.M)
    check(len(start) == 1, "GNU cut")
    check(all(v in labels for v in fields.values()), "entry locals")
    check("let " + labels["native_argv"] + ": bald_native_argv::Parse;" in body, "native Parse type")
    check("let mut " + labels["argv"] + ": std::vec::Vec<&str>;" in body, "prepared argv type")
    p = PathCheck(body, start[0], {k: labels[v] for k, v in fields.items()})
    p.call("@pe = ParserDriver::is_pe(copy @selected)")
    p.emit("let .ok pe := (ParserDriver.is_pe f.selected).match | none")
    proceed, p.pc = p.read("switchInt(copy @defaultPe) -> [0: BB, otherwise: BB];")
    blocked, p.pc = p.read("switchInt(copy @pe) -> [0: BB, otherwise: BB];")
    check(p.pc == proceed != blocked, "default PE gate")
    p.emit("guard (!(f.defaultPe && !pe))")
    p.call("@syntax = ParserDriver::elf_lld_syntax(copy @selected)")
    p.emit("let .ok elfSyntax := (ParserDriver.elf_lld_syntax f.selected).match | none")
    p.call("@driver = ParserDriver::grammar(copy @selected)")
    p.emit("let .ok driver := (ParserDriver.grammar f.selected).match | none")

    def words(name):
        p.call(f"@ref{name} = &@words; @{name} = <Vec<&str> as Deref>::deref(copy @ref{name})")

    words("scan")
    p.call("@args = chroot_args_with_driver(copy @scan, copy @driver)")
    p.call("@root = prescan::<'_, FlatMap<Filter<bald_driver_options::scan::Options<'_, '_>, "
           "{closure@chroot_args_with_driver::{closure#2}}>, std::iter::Chain<std::iter::Once<&str>, "
           "Copied<std::slice::Iter<'_, &str>>>, {closure@chroot_args_with_driver::{closure#3}}>>(move @args)")
    p.emit("let root ← Chroot.prescan f.words")
    p.branch("@rootLive = const true; switchInt(copy @syntax)", "0", "elfSyntax")
    p.go("@remapLive = const true; @remap = Option::<Box<dyn for<'a> Fn(&'a std::path::Path, usize) "
         "-> Option<PathBuf> + Send + std::marker::Sync>>::None")
    p.emit("let scriptRemap := none")
    p.call("@lld = ParserDriver::lld_semantics(copy @selected)")
    p.emit("let .ok lld := (ParserDriver.lld_semantics f.selected).match | none")
    p.branch("switchInt(copy @lld)", "0", "lld")
    p.go("@elfLld = const false")
    p.emit("let elfLld := false")
    p.branch("@a = &@program; @b = &@syntax; @c = &@elfLld; @version = {closure@~} "
             "{ program: move @a, syntax: move @b, elf_lld: move @c }; "
             "@d = &mut @probe; @e = &@driver; @g = &@version; @h = &@program; "
             "@render = {closure@~} { probe_wasm: move @d, driver: move @e, version: move @g, program: move @h }; "
             "switchInt(copy @lld)", "0", "lld")
    native, p.pc, other = p.read("@driverTag = discriminant(@driver); switchInt(move @driverTag) -> "
                                "[0: BB, 1: BB, otherwise: BB];")
    check(native == p.pc != other, "Native/Gnu joint edge")
    p.emit("let .Gnu := driver | none")
    p.go("@gnuScan = const true")
    p.branch("switchInt(move @gnuScan)", "otherwise")
    words("emu")
    p.call("@emulated = gnu_emulation_prescan(copy @emu, copy @configured)")
    p.success("emulated", "try", "disc", "()")
    p.emit("guard (← prescan f.words f.configured)")
    words("warn")
    p.call("@policy = warning_controls(copy @warn, copy @driver, copy @lld)")
    p.emit("let (fatal, silent) ← warningControls f.words driver lld")
    promoted, = p.call("@fatal = copy (@policy.0: std::option::Option<bool>); @silent = copy (@policy.1: bool); "
           "@borrow = &@fatal; @yes = const parse_with_diagnostics_inner::<'_, I>::promoted[NUM]; "
           "@test = <Option<bool> as PartialEq>::eq(move @borrow, move @yes)")
    check(re.search(r"^const parse_with_diagnostics_inner::promoted\[" + promoted +
                                  r"\]: &Option<bool> = \{[^{}]+bb0: \{\s*_1 = Option::<bool>::Some\(const true\);"
                                  r"\s*_0 = &_1;\s*return;\s*\}", mir, re.M), "fatal constant")
    p.branch("switchInt(move @test)", "0", "fatal == some true")
    p.branch("switchInt(copy @silent)", "0", "silent")
    p.call("@unknown = Vec::<anyhow::Error>::new()")
    p.emit("let errors := (f.diagnostics, [])")
    p.call("@unknownLive = const true; @errors = &mut @unknown; @pair = (copy @diag, copy @errors); "
           "@rootLive = const false; @owned = move @root; @flags = Flags::for_program(copy @program)")
    p.emit("let flags ← Slash.forProgram f.program")
    p.call("@optionsLive = const true; @opts = (move @owned, move @flags, copy @selected); "
           "@nativeLive = const false; @passNative = const true; @parse = move @native; "
           "@remapLive = const false; @passRemap = const true; @script = move @remap; "
           "@requested = copy (@hints.0: std::option::Option<bool>); @slot = &mut @rejected; "
           "@reject = Option::<&mut Option<RejectedElfInputs<'_>>>::as_deref_mut(move @slot)")
    p.emit("let options := (root, flags, f.selected)")
    words("argv")
    p.call("@mode = bald_args_parse_macho::dylib_versions::Target::<'_>::for_driver(copy @target, copy @driver)")
    p.emit("let input := (f.words, forDriver f.target driver, f.program)")
    p.call("@last = (copy @argv, move @mode, copy @program); @optionsLive = const false; "
           "@passNative = const false; @passRemap = const false; "
           "@result = parse_options(move @pair, move @opts, move @parse, move @script, "
           "move @requested, move @reject, move @last)")
    p.emit("let call := Call.mk errors options f.native scriptRemap f.requested f.rejected input")
    p.emit("return ⟨pe, elfSyntax, driver, lld, elfLld, fatal, silent, call⟩")
    return ["def parse_with_diagnostics_inner {D R : Type} (f : Frame D R) : Option (Reached D R) := do", *p.lines]


def generate(mirs):
    return "\n".join(["import DriverCommandInitTypes", "", "namespace DriverCommandInit",
                      "open bald_args_pe_gnu bald_args_pe_gnu.bald_driver_options", "",
                      *warnings(mirs["driver-options"]), "", *target(mirs["args-parse-macho"]), "",
                      *caller(mirs["args"]), "", "end DriverCommandInit", ""])


def controls(mirs):
    # Edit operands, guards and payload flow independently inside the selected function.
    body = function(mirs["args"], CALLER)
    scan = function(mirs["driver-options"], "warning_controls")
    edits = [
        ("is_pe(copy _34)", "is_pe(copy _39)"),
        ("0: bb21, otherwise: bb17", "0: bb17, otherwise: bb21"),
        ("elf_lld_syntax(copy _34)", "lld_semantics(copy _34)"),
        ("chroot_args_with_driver(copy _49, copy _46)", "chroot_args_with_driver(copy _35, copy _46)"),
        ("0: bb34, otherwise: bb27", "0: bb27, otherwise: bb34"),
        ("_61 = ParserDriver::lld_semantics", "_61 = ParserDriver::elf_lld_syntax"),
        ("0: bb45, 1: bb45", "0: bb45, 1: bb44"),
        ("gnu_emulation_prescan(copy _78, copy _39)", "gnu_emulation_prescan(copy _78, copy _37)"),
        ("0: bb52, 1: bb51", "0: bb51, 1: bb52"),
        ("warning_controls(copy _85, copy _46, copy _61)", "warning_controls(copy _85, copy _46, copy _45)"),
        ("0: bb57, otherwise: bb56", "0: bb56, otherwise: bb57"),
        ("0: bb59, otherwise: bb58", "0: bb58, otherwise: bb59"),
        ("_94 = (copy _2, copy _95)", "_94 = (copy _1, copy _95)"),
        ("_97 = move _47", "_97 = move _51"),
        ("Flags::for_program(copy _4)", "Flags::for_program(copy _39)"),
        ("_99 = move _29", "_99 = move _27"),
        ("_100 = move _51", "_100 = move _47"),
        ("_101 = copy (_5.0:", "_101 = copy (_5.1:"),
        ("_103 = &mut _15", "_103 = &mut _14"),
        ("for_driver(copy _10, copy _46)", "for_driver(copy _10, copy _34)"),
        ("_104 = (copy _105, move _107, copy _4)", "_104 = (copy _85, move _107, copy _4)"),
        ("parse_options(move _94, move _96", "parse_options(move _96, move _94"),
    ]
    mutations = [("args", body, old, new) for old, new in edits]
    mutations += [
        ("driver-options", scan, "0: bb1, otherwise: bb4", "0: bb4, otherwise: bb1"),
        ("driver-options", scan, "_0 = (move _5, const false)", "_0 = (move _5, const true)"),
        ("args-parse-macho", mirs["args-parse-macho"], "_0 = Target::<'_>::Options;\n        goto -> bb9;",
         "_0 = Target::<'_>::Macho;\n        goto -> bb9;"),
    ]
    for package, scope, old, new in mutations:
        check(scope.count(old) == 1, "stale CommandInit mutation " + old)
        bad = mirs[package].replace(scope, scope.replace(old, new), 1)
        try:
            generate({**mirs, package: bad})
        except ValueError:
            continue
        raise ValueError("accepted mutation " + old)
    return len(mutations)


MODULE = "DriverCommandInit"
PARTS = {"Chroot": chroot, "Emulation": emulation, "Slash": slash}


def compile_lean(directory, path, suffix):
    module = MODULE + suffix
    file = directory / (module + ".lean")
    if not suffix.endswith("Mir"):
        file.write_bytes((ROOT / "verification" / file.name).read_bytes())
    run = subprocess.run(["lean", "-DwarningAsError=true", "-o", module + ".olean", file.name],
                         cwd=directory, env=dict(os.environ, LEAN_PATH=path), text=True,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(run.stdout, end="", flush=True)
    run.check_returncode()
    audits = re.findall(r"^#print axioms (\w+)$", file.read_text(), re.M)
    for name in audits:
        audit = re.search(r"'DriverCommandInit(?:\.\w+)*\." + name +
                          r"' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", run.stdout)
        check(audit, "missing audit " + name)
        if audit[1]:
            check(set(re.split(r",\s*", audit[1])) <= {"propext", "Classical.choice", "Quot.sound"},
                  "unexpected axioms " + name)
    return len(audits)


def verify_mode(base, libs, checked):
    flag = str(checked).lower()
    directory = base / flag
    directory.mkdir()
    os.environ.update(CARGO_PROFILE_DEV_OVERFLOW_CHECKS=flag, CARGO_PROFILE_DEV_DEBUG_ASSERTIONS=flag)
    mirs = {}
    for name in PACKAGES:
        file = directory / (name + ".mir")
        emit_mir("bald-" + name, file)
        mirs[name] = file.read_text()
    catalog = base / "ae" / "args"
    mode = catalog / ("checked" if checked else "unchecked")
    path = os.pathsep.join(map(str, [directory, mode / "args-pe-gnu/clean", mode / "native-argv/clean",
                                     catalog / "modules", base / "refs", libs]))
    (directory / (MODULE + "Mir.lean")).write_text(generate(mirs))
    rejected = controls(mirs)
    order = ["Words"]
    for suffix, part in PARTS.items():
        (directory / (MODULE + suffix + "Mir.lean")).write_text(part.generate(mirs, checked))
        rejected += part.controls(mirs, checked)
        order.extend([suffix + "Mir", suffix])
    order.extend(["Types", "Mir", "", "Controls"])
    audits = sum(compile_lean(directory, path, suffix) for suffix in order)
    check(audits == 14 and rejected == 54, "incomplete CommandInit controls")
    print(f"overflow and debug assertions {flag}: {len(order)} modules, {audits} audits, "
          f"{rejected} mutations rejected", flush=True)


def verify(fork, base):
    declarations()
    version = subprocess.check_output(["rustc", "-vV"], cwd=ROOT, text=True)
    check("commit-hash: 0ef1bc386059596dada8fb65b50425aab2ea637a" in version, version)
    check(struct.calcsize("P") == 8 and not os.getenv("CARGO_BUILD_TARGET"), "use the native 64-bit host")
    os.environ.pop("BALD_MIR_DIR", None)
    subprocess.run([ROOT / "scripts/check-lean-version.sh"], check=True)
    subprocess.run([ROOT / "scripts/check-crates-aeneas.py", "--format", "args", "--clean-only",
                    "--keep", base / "ae", fork, "args-pe-gnu", "native-argv"], check=True)
    libs = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                   cwd=fork / "backends/lean", text=True).strip()
    refs = base / "refs"
    refs.mkdir()
    subprocess.run(["python3", "../scripts/compile-lean.py", "--deps", "DriverGnuDomain"],
                   cwd=ROOT / "verification", env=dict(os.environ, LEAN_PATH=str(refs)), check=True)
    for checked in (True, False):
        verify_mode(base, libs, checked)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fork", type=Path)
    parser.add_argument("--keep", type=Path)
    options = parser.parse_args()
    if options.keep:
        destination = options.keep.resolve()
        check(not destination.is_relative_to(ROOT), "keep output outside Git")
        destination.mkdir()
        verify(options.fork.resolve(), destination)
    else:
        with tempfile.TemporaryDirectory() as tmp:
            verify(options.fork.resolve(), Path(tmp))
