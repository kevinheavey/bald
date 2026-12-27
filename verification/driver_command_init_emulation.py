"""Project the GNU prescan's no-candidate, no-configuration success path.

rposition's index is unused when it returns None, so observe just whether
reverse search found a match. The two Option layers distinguish leaving the
projection from a Rust None. We rely on standard iterator, str prefix,
Option/Try and Result semantics on normal returns.
"""
from driver_eager_population import PathCheck, function, location
from proof_mir import check


def generate(mirs: dict[str, str], checked: bool) -> str:
    """All three MIR paths have the same instructions in both arithmetic modes."""
    options = mirs["driver-options"]
    predicate = function(options, "gnu_emulation_option::{closure#0}")
    site = location(predicate)
    check(predicate.splitlines()[0] == f"fn gnu_emulation_option::{{closure#0}}(_1: &mut {site}, _2: &&str) -> bool {{",
          "unexpected rposition predicate")
    p = PathCheck(predicate, locals_={"out": "_0", "env": "_1", "word": "_2"})
    prefix = '"-m"'
    p.call("@s = no_retag copy (*@word); @out = core::str::<impl str>::starts_with::<&str>"
           f"(copy @s, const {prefix})")
    p.read("return;")

    scan = function(options, "gnu_emulation_option")
    check(scan.splitlines()[0] == "fn gnu_emulation_option(_1: &[&str]) -> Option<EmulationOption<'_>> {",
          "unexpected gnu_emulation_option")
    p = PathCheck(scan, locals_={"out": "_0", "args": "_1"})
    p.call("@iter = core::slice::<impl [&str]>::iter(copy @args)")
    p.call("@ref = &mut @iter; @last = <std::slice::Iter<'_, &str> as Iterator>::rposition::"
           f"<{site}>(move @ref, const ZeroSized: {site})")
    p.emit(f"let last := argv.reverse.find? (fun word => word.startsWith {prefix})")
    p.call("@flow = <Option<usize> as Try>::branch(move @last)")
    p.branch("@disc = discriminant(@flow); switchInt(move @disc)", "1", "last.isNone",
             cases="0: BB, 1: BB, otherwise: BB")
    p.call("@out = <Option<EmulationOption<'_>> as FromResidual<Option<!>>>::from_residual(const Option::<!>::None)")
    p.read("return;")
    p.emit("pure none")

    prescan = function(mirs["args"], "gnu_emulation_prescan")
    check(prescan.splitlines()[0] == "fn gnu_emulation_prescan(_1: &[&str], _2: Option<&str>) -> Result<(), anyhow::Error> {",
          "unexpected gnu_emulation_prescan")
    q = PathCheck(prescan, locals_={"out": "_0", "argv": "_1", "configured": "_2"})
    q.call("@option = gnu_emulation_option(copy @argv)")
    q.emit("let option ← emulationOption argv")
    q.branch("@disc = discriminant(@option); switchInt(move @disc)", "0", "option.isSome",
             cases="0: BB, 1: BB, otherwise: BB")
    q.go("@chosen = copy @configured")
    q.emit("let chosen := configured")
    q.branch("@disc2 = discriminant(@chosen); switchInt(move @disc2)", "0", "chosen.isSome",
             cases="0: BB, 1: BB, otherwise: BB")
    q.go("@out = Result::<(), anyhow::Error>::Ok(const ())")
    q.read("return;")
    q.emit("pure true")
    return "\n".join([
        "import Std", "", "namespace DriverCommandInit", "",
        "def emulationOption (argv : List String) : Option (Option Unit) := do", *p.lines, "",
        "def prescan (argv : List String) (configured : Option String) : Option Bool := do", *q.lines, "",
        "def emulation (argv : List String) := prescan argv none", "", "end DriverCommandInit", ""
    ])


def controls(mirs, checked):
    cases = [
        ("driver-options", "gnu_emulation_option::{closure#0}", 'const "-m"', 'const "-s"'),
        ("driver-options", "gnu_emulation_option", "rposition::", "position::"),
        ("driver-options", "gnu_emulation_option", "branch(move _3)", "branch(move _1)"),
        ("driver-options", "gnu_emulation_option", "0: bb5, 1: bb6", "0: bb6, 1: bb5"),
        ("args", "gnu_emulation_prescan", "gnu_emulation_option(copy _1)", "gnu_emulation_option(copy _2)"),
        ("args", "gnu_emulation_prescan", "0: bb4, 1: bb3", "0: bb3, 1: bb4"),
        ("args", "gnu_emulation_prescan", "_3 = copy _2", "_3 = copy _1"),
        ("args", "gnu_emulation_prescan", "0: bb10, 1: bb11", "0: bb11, 1: bb10"),
        ("args", "gnu_emulation_prescan", "Ok(const ())", "Err(const ())"),
    ]
    for crate, name, before, after in cases:
        body = function(mirs[crate], name)
        check(body.count(before) == 1, before)
        altered = mirs[crate].replace(body, body.replace(before, after), 1)
        try:
            generate({**mirs, crate: altered}, checked)
        except ValueError:
            continue
        raise ValueError(f"missed GNU emulation MIR mutation: {after}")
    return len(cases)
