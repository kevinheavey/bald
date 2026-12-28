"""Replay the post-diagnosis fragment on pinned rustc development MIR.

Run python3 verification/driver_post_apply.py. If LEAN_PATH is set, it
must contain DriverRouteEvidenceArgs and its dependencies.

As in bind_orphans, regenerate the Lean fragment and compare byte-for-byte.
Keep every statement in a selected normal block, including both switch arms.
Untranslated blocks are holes in the partial program, never successful exits.
"""
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import tomllib

from proof_mir import check

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
LEAN = HERE / "aeneas"
[ENTRY] = tomllib.loads((LEAN / "control/driver-post-apply.toml").read_text()).values()


def blocks(mir, name):
    [body] = re.findall(r"^fn " + name + r"\(.*?^\}", mir, re.M | re.S)
    rows = re.findall(r"^    bb(\d+): \{\n(.*?)^    \}", body, re.M | re.S)
    result = {int(i): " ".join(text.split()) for i, text in rows}
    check(len(result) == len(rows), "duplicate block")
    return result


def place(s):
    s = s.replace("[(std::string::String, usize, usize)]", "[Counts]")
    path = []
    while m := re.fullmatch(r"\((.+)\.(\d+): [^()]+\)", s):
        path.insert(0, int(m[2]))
        s = m[1]
    m = re.fullmatch(r"_(\d+)|\(\*_(\d+)\)", s)
    check(m, f"unsupported place {s}")
    return f"{m[1] or m[2]} {path}"


def expr(s):
    if m := re.fullmatch(r"(?:no_retag )?(?:copy|move) (.+)|&(\(\*_\d+\))", s):
        return ".read " + place(m[1] or m[2])
    if m := re.fullmatch(r"discriminant\((.+)\)", s):
        return ".tag " + place(m[1])
    if m := re.fullmatch(r"\(move _(\d+), move _(\d+)\)", s):
        return f".pair {m[1]} {m[2]}"
    for pattern, op in [
        ("core::slice::<impl [String]>::is_empty(copy _", "empty"),
        ("<Result<(), anyhow::Error> as Try>::branch(move _", "branch"),
        ("Result::<Vec<SectionFold>, anyhow::Error>::Ok(move _", "ok"),
    ]:
        if m := re.fullmatch(re.escape(pattern) + r"(\d+)\)", s):
            return f".{op} {m[1]}"
    return {'const "gc"': ".gc", "const true": ".scalar 1", "const false": ".scalar 0",
            "Vec::<SectionFold>::new()": ".newVec",
            "Result::<(), anyhow::Error>::Ok(const ())": ".okUnit"}[s]


def lower_block(body):
    lines = body.removesuffix(";").split("; ")
    last = lines.pop()
    if last == "return":
        end = ".ret"
    elif m := re.fullmatch(r"goto -> bb(\d+)", last):
        end = ".jump " + m[1]
    elif m := re.fullmatch(r"switchInt\((?:move|copy) _(\d+)\) -> \[(.+), otherwise: bb(\d+)\]", last):
        arms = []
        for arm in m[2].split(", "):
            key, to = arm.split(": bb")
            arms.append((int(key), int(to)))
        end = f".switch {m[1]} {arms} {m[3]}"
    else:
        m = re.fullmatch(r"_(\d+) = (.+) -> \[return: bb(\d+), unwind continue\]", last)
        check(m, last)
        call = re.fullmatch(r"(report_why_live|Timer::enabled|Timer::phase)\((.*)\)", m[2])
        if call:
            fn = {"report_why_live": "report", "Timer::enabled": "enabled", "Timer::phase": "phase"}[call[1]]
            args = [int(re.fullmatch(r"(?:copy|move) _(\d+)", a)[1]) for a in call[2].split(", ")]
            end = f".call {m[1]} .{fn} {args} {m[3]}"
        else:
            lines.append(f"_{m[1]} = {m[2]}")
            end = ".jump " + m[3]
    writes = []
    for line in lines:
        m = re.fullmatch(r"_(\d+) = (.*)", line)
        check(m, f"nonlocal write or unsupported operation {line}")
        writes.append(f"({m[1]}, {expr(m[2])})")
    return "⟨[" + ", ".join(writes) + "], " + end + "⟩"


def phase_blocks(timing):
    # Disabling overflow checks removes three intervening blocks. Rename
    # both definitions and uses by a permutation, preserving every edge.
    code = blocks(timing, r"<impl [^\n]+>::phase")
    if code.get(47) == "return;":
        swap = {47: 50, 50: 47}
        code = {swap.get(i, i): re.sub(r"bb(47|50)\b", lambda m: f"bb{swap[int(m[1])]}", s)
                for i, s in code.items()}
    return code


def lower(post, timing):
    rows = ["def program : Program := fun f pc =>", "  match f, pc with"]
    for fn, code in [
        ("enabled", blocks(timing, r"<impl [^\n]+>::enabled")),
        ("phase", phase_blocks(timing)),
        ("report", blocks(post, "report_why_live")),
        ("apply", blocks(post, "apply")),
    ]:
        for i in ENTRY[fn]:
            rows.append(f"  | .{fn}, {i} => some {lower_block(code[i])}")
    return "\n".join(rows + ["  | _, _ => none", ""])


def extract(work, packages, flag):
    dest = work / flag
    dest.mkdir()
    # Plain cargo check omits optimized dependency MIR needed by the
    # caller (e.g. bald-timing uses nix::getrusage). Ask for MIR too,
    # after Cargo resolves its own flags. The usual proof wrapper still
    # selects the inspected libraries and sets their output paths last.
    wrapper = dest / "emit.sh"
    wrapper.write_text(
        '#!/bin/sh\n'
        'if [ -n "${CARGO_CRATE_NAME:-}" ]; then set -- "$@" --emit=mir; fi\n'
        'exec "$BALD_PROOF_WRAPPER" "$@"\n')
    wrapper.chmod(0o700)
    # Keep even Cargo's separately configurable intermediate artifacts private.
    # A fresh target forces the wrapper to run for every selected package.
    env = dict(os.environ, CARGO_BUILD_BUILD_DIR=str(dest / "target"),
               BALD_MIR_DIR=str(dest), BALD_MIR_PACKAGES=" ".join(packages),
               RUSTC_WRAPPER=str(wrapper), BALD_PROOF_WRAPPER=str(ROOT / "scripts/emit-proof-mir.sh"),
               CARGO_TARGET_DIR=str(dest / "target"),
               CARGO_PROFILE_DEV_DEBUG_ASSERTIONS=flag, CARGO_PROFILE_DEV_OVERFLOW_CHECKS=flag,
               CARGO_PROFILE_DEV_DEBUG="0", CARGO_INCREMENTAL="0")
    args = [arg for package in packages for arg in ("-p", package)]
    subprocess.run(["cargo", "check", "--quiet", "--locked", "--lib", "--no-default-features", *args],
                   cwd=ROOT, env=env, check=True)
    return read_mir(dest, packages)


def read_mir(dest, packages):
    for package in packages:
        [path] = dest.glob(f"{package}.*.mir")
        yield path.read_text()


def verify(post, timing, finish):
    check_fields()
    common = (ROOT / "crates/bald-args-common/src/lib.rs").read_text()
    check(re.search(r"pub enum IcfArg \{\s*#\[default\]\s*None,\s*Safe,\s*All,\s*\}", common), "IcfArg tags")
    text = (LEAN / "DriverPostApply.lean").read_text()
    expected = text.split("-- BEGIN MIR\n")[1].split("-- END MIR")[0]
    check(lower(post, timing) == expected, "apply, report or timer projection changed")
    exit_pc = 47 if "0: bb47, otherwise: bb2]" in timing else 50
    controls = []
    for target, before, after in [
        (post, "0: bb28, otherwise: bb1]", "0: bb1, otherwise: bb28]"),
        (post, "0: bb3, otherwise: bb2]", "0: bb2, otherwise: bb3]"),
        (post, "is_empty(copy _27)", "is_empty(copy _3)"),
        (post, "1: bb34, 0: bb38", "1: bb38, 0: bb34"),
        (post, "0: bb43, otherwise: bb39", "0: bb39, otherwise: bb43"),
        (post, "Ok(move _70)", "Ok(move _71)"),
        (post, "_55 = const \"gc\";", "(*_12) = move _99; _55 = const \"gc\";"),
        (post, "_55 = const \"gc\";", "(*_13) = move _99; _55 = const \"gc\";"),
        (timing, f"0: bb{exit_pc}, otherwise: bb2]", f"0: bb2, otherwise: bb{exit_pc}]"),
    ]:
        check(before in target, before)
        mutant = target.replace(before, after)
        try:
            result = lower(mutant, timing) if target is post else lower(post, mutant)
        except ValueError as error:
            check("nonlocal write" in str(error), error)
            continue
        check(result != expected, f"missed {before}")
        if before in {"0: bb28, otherwise: bb1]", "0: bb3, otherwise: bb2]", "Ok(move _70)"}:
            theorem = "report_why_live" if before.startswith("0: bb3,") else "apply_preserves"
            controls.append((theorem, text.replace(expected, result)))
    verify_caller(finish)
    return controls


def reject(work, env, controls):
    for theorem, mutant in controls:
        path = work / "Mutant.lean"
        path.write_text(mutant)
        result = subprocess.run(["lean", "-DwarningAsError=true", path], cwd=work, env=env,
                                text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        start = mutant.index(f"theorem {theorem} ")
        line = mutant.count("\n", 0, mutant.index("rfl", start)) + 1
        check(result.returncode and f"Mutant.lean:{line}:" in result.stdout
              and "Tactic `rfl` failed" in result.stdout, result.stdout)
        print(f"mutation rejected by {theorem}")


def main():
    subprocess.run([ROOT / "scripts/check-lean-version.sh"], cwd=ROOT, check=True)
    pin = tomllib.loads((ROOT / "rust-toolchain.toml").read_text())["toolchain"]["channel"]
    version = subprocess.check_output(["rustc", "-V"], cwd=ROOT, text=True)
    check(version.split()[1] == pin, version)
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp).resolve()
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(filter(None, [str(work), os.getenv("LEAN_PATH")])))
        if not os.getenv("LEAN_PATH"):
            subprocess.run([sys.executable, ROOT / "scripts/compile-lean.py", "--deps", ENTRY["reference"]],
                           env=env, cwd=HERE, check=True)
        for flag in ["true", "false"]:
            with tempfile.TemporaryDirectory(dir=work) as dest:
                controls = verify(*extract(Path(dest), ENTRY["packages"], flag))
            print(f"{version.strip()} debug-assertions={flag} overflow-checks={flag}: MIR and controls passed")
        # Both modes must regenerate the very same program.
        for name in ENTRY["modules"]:
            subprocess.run(["lean", "-DwarningAsError=true", "-o", work / f"{name}.olean", f"{name}.lean"],
                           env=env, cwd=LEAN, check=True)
        reject(work, env, controls)


def field_names(crate, name, source="lib.rs"):
    text = (ROOT / "crates" / f"bald-{crate}" / "src" / source).read_text()
    [body] = re.findall(rf"^pub struct {name}\b[^\n]*\{{\n(.*?)^\}}", text, re.M | re.S)
    return re.findall(r"^    (?:pub )?(\w+):", body, re.M)


def check_fields():
    # MIR projections are by declaration index, not by memory offset.
    for name, fields in [
        ("PostResolutionRequest", "options timer output_transaction files dsos needed archive_counts arch resolution discarded"),
        ("PostResolutionOptions", "no_define_common executable why_live symbol_counts icf"),
        ("WhyLiveOptions", "symbols gc_sections entry"),
        ("IcfOptions", "binding merge_prescan prescan stats mode relocatable"),
    ]:
        want = fields.split()
        check(field_names("elf-finish-post-resolution", name)[:len(want)] == want, name)
    check(field_names("args-elf", "LinkArgs") == ["common", "elf"], "link arguments")
    check(field_names("args-elf", "ElfArgs")[0] == "output_kind", "output kind")
    check(field_names("timing", "Timer")[:2] == ["print", "trace"], "timer switches")
    check(field_names("layout-dyn-common", "BindingPolicy", "binding.rs")[7] == "lld", "lld")


def caller(finish):
    # The projected result of from_args is independent of all its
    # other fields. Only the output-kind queries feed executable.
    binding = (ROOT / "crates/bald-layout-dyn-common/src/binding.rs").read_text()
    check(binding.count("lld: args.linking.ld_lld,") == 1, "binding bit")
    elf = (ROOT / "crates/bald-args-elf/src/lib.rs").read_text()
    for fn, kind in [("shared", "Shared"), ("relocatable", "Relocatable")]:
        check(f"pub const fn is_{fn}(self) -> bool {{ matches!(self, Self::{kind}) }}" in
              " ".join(elf.split()), fn)
    # Reviewed closure body, including calls that compute unused options.
    # This projection starts at the call, after those expressions return.
    # Check the full body before following the named fields back to captures.
    code = blocks(finish, r"finish_link_expanded::\{closure#18\}")
    text = "\n".join(code.values())
    check(list(code) == list(range(31)), "call blocks")
    check(hashlib.sha256(text.encode()).hexdigest() ==
          "df7815429caa7263e5b41d362c064e6c0b7735b575cd08b0c11982a4f5cad418", "review call closure")
    for op in [
        "_0 = apply(copy _2, copy _52, move _3)",
        "_85 = no_retag copy ((*_1).12: &mut bald_resolve_types::Resolution<'_>)",
        "_86 = no_retag copy ((*_1).13: &mut std::vec::Vec<std::option::Option<std::vec::Vec<bool>>>)",
        "_51 = <Vec<Option<Vec<bool>>> as DerefMut>::deref_mut(copy _86)",
        "resolution: copy _85, discarded: copy _51",
        "_6 = Not(move _9)", "_7 = OutputKind::is_shared(move _8)",
        "_9 = OutputKind::is_relocatable(move _10)", "_27 = OutputKind::is_relocatable(move _28)",
        "_20 = BindingPolicy::<'_>::from_args(copy _60, copy _61)",
    ]:
        check(op in text, op)
    # The same closure goes to FnMut directly and to the scope callback.
    [closure] = re.findall(r"debug apply_post_resolution => (_\d+);", finish)
    [capture] = re.findall(rf"^        {closure} = \{{closure@.*?\}} \{{(.*?)\}};", finish, re.M)
    captures = dict(f.split(": ") for f in capture.split(", "))
    check(list(captures)[1:3] == ["args__common", "args__elf"]
          and list(captures)[12:] == ["resolution", "discarded"], "captures")
    for name in ("resolution", "discarded"):
        reg = captures[name].split()[1]
        [target] = re.findall(rf"^        {reg} = &mut (_\d+);", finish, re.M)
        check(f"debug {name} => {target};" in finish, name)
    for i, key in enumerate(("common", "elf")):
        reg = captures[f"args__{key}"].split()[1]
        [target] = re.findall(rf"^        {reg} = no_retag copy \(\(\*(_\d+)\)\.{i}:", finish, re.M)
        check(f"debug args => {target};" in finish, key)
    check(finish.count(f"= &mut {closure};") == 2 and
          len(re.findall(r"374:37: 374:58\} as FnMut.*?::call_mut\(", finish)) == 2, "apply sites")

    def operand(reg, field):
        [value] = re.findall(rf"^{reg} = [^\n;]*? {field}: (?:copy|move) (_\d+)", text.replace("; ", "\n"), re.M)
        return value

    def read(reg, typ):
        # Deref of &Vec preserves elements and as_deref preserves None.
        if m := re.search(rf"{reg} = (?:<Vec<String> as Deref>::deref|Option::<PathBuf>::as_deref)"
                          r"\((?:copy|move) (_\d+)\)", text):
            reg = m[1]
        [rhs] = re.findall(rf"{reg} = (?:copy |&)(\([^;]+\));", text)
        src, *path = map(int, re.findall(r"\d+", place(rhs)))
        [capture] = re.findall(rf"_{src} = no_retag copy \(\(\*_1\)\.(\d+):", text)
        if typ == "CommonArgs":
            check(capture == "1" and len(path) == 1, "common")
            return field_names("args-common", typ)[path[0]]
        check(capture == "2" and len(path) == 2, typ)
        section = field_names("args-elf", "ElfArgs")[path[0]]
        check(typ.lower() == section + "args", section)
        return field_names("args-elf", typ)[path[1]]

    opts = operand("_3", "options")
    why = operand(opts, "why_live")
    icf = operand(opts, "icf")
    check(operand(opts, "executable") == "_6" and operand(icf, "binding") == "_20"
          and operand(icf, "relocatable") == "_27", "kind and binding")
    common = read(operand(opts, "no_define_common"), "LinkingArgs")
    names = read(operand(why, "symbols"), "DiagnosticsArgs")
    gc = read(operand(why, "gc_sections"), "LayoutArgs")
    counts = read(operand(opts, "symbol_counts"), "DiagnosticsArgs")
    mode = read(operand(icf, "mode"), "CommonArgs")
    return f"""def atCall (a : Captured) : Options where
  noDefineCommon := a.{common}
  executable := !a.shared && !a.relocatable
  symbols := a.{names}
  gc := a.{gc}
  counts := a.{counts}
  lld := a.ld_lld
  icf := a.{mode}
  relocatable := a.relocatable
"""


def verify_caller(finish):
    text = (LEAN / "DriverPostApplyCall.lean").read_text()
    expected = text.split("-- BEGIN CALL\n")[1].split("-- END CALL")[0]
    check(caller(finish) == expected, "caller wiring")
    for before, after in [("mode: move _26", "mode: move _27"), ("symbols: copy _12", "symbols: copy _29"),
                          ("resolution: copy _85", "resolution: copy _86")]:
        check(before in finish, before)
        try:
            caller(finish.replace(before, after))
        except ValueError as error:
            check(str(error) == "review call closure", error)
            continue
        raise ValueError(f"missed {before}")


if __name__ == "__main__":
    main()
