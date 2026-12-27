"""Project the inactive chroot scan from pinned dev MIR.

The standard iterator laws used here are slice::iter/any, empty filter
and flat_map, into_iter and Option operations on None. We check the actual
Options::next (including its Try edge) and prescan through its first next.
An active scan is outside the projection, even for an operand named --chroot.
"""
import re

from driver_eager_population import PathCheck, function, location
from proof_mir import check


SCAN = "chroot_args_with_driver"


def marker(mir):
    body = function(mir, SCAN + "::{closure#0}")
    p = PathCheck(body)
    p.call("@dash = core::str::<impl str>::starts_with::<char>(copy _2, const '-')")
    no, p.pc = p.read("switchInt(move @dash) -> [0: BB, otherwise: BB];")
    p.call('@long = <str as PartialEq>::eq(copy _2, const "--chroot")')
    p.pc, hit = p.read("switchInt(move @long) -> [0: BB, otherwise: BB];")
    p.call('@short = <str as PartialEq>::eq(copy _2, const "-chroot")')
    p.pc, also = p.read("switchInt(move @short) -> [0: BB, otherwise: BB];")
    check(also == hit, "chroot equality join")
    p.go("@equal = const false")
    join = p.pc
    p.pc = hit
    p.go("@equal = const true")
    check(p.pc == join, "chroot equality result")
    p.pc, yes = p.read("switchInt(move @equal) -> [0: BB, otherwise: BB];")
    p.call('@attached = core::str::<impl str>::starts_with::<&str>(copy _2, const "--chroot=")')
    p.pc, also = p.read("switchInt(move @attached) -> [0: BB, otherwise: BB];")
    check(also == yes, "chroot prefix join")
    p.call('_0 = core::str::<impl str>::starts_with::<&str>(copy _2, const "-chroot=")')
    end = p.pc
    p.read("return;")
    for pc, result in [(no, "false"), (yes, "true")]:
        p.pc = pc
        p.go("_0 = const " + result)
        check(p.pc == end, "chroot marker return")
    return location(body), '''def marker (arg : String) : Bool :=
  arg.startsWith '-' && (arg == "--chroot" || arg == "-chroot" ||
    arg.startsWith "--chroot=" || arg.startsWith "-chroot=")
'''


def options(mir, checked):
    def method(name, args):
        names = re.findall(r"^fn (scan::<impl at [^\n>]+>::" + name + r")\(" + re.escape(args), mir, re.M)
        check(len(names) == 1, f"expected Options::{name}")
        return PathCheck(function(mir, names[0]))

    p = method("new", "_1: &[&str], _2: Driver) -> Options<'_, '_>")
    p.read("_0 = Options::<'_, '_> { args: copy _1, at: const 0_usize, driver: copy _2 }; return;")
    p = method("next", "_1: &mut Options<'_, '_>) -> Option<(&str, &[&str])>")
    p.call("@slice = no_retag copy ((*_1).0: &[&str]); @index = copy ((*_1).1: usize); "
           "@got = core::slice::<impl [&str]>::get::<usize>(copy @slice, move @index)")
    p.call("@flow = <Option<&&str> as Try>::branch(move @got)")
    p.branch("@disc = discriminant(@flow); switchInt(move @disc)", "1", "args[cursor]?.isNone",
             cases="0: BB, 1: BB, otherwise: BB")
    p.call("_0 = <Option<(&str, &[&str])> as FromResidual<Option<!>>>::from_residual(const Option::<!>::None)")
    check(p.pc == ("15" if checked else "14"), "Options::next dev mode")
    p.read("return;")
    return p.lines


def inactive(mir, checked, mark):
    body = function(mir, SCAN + "::{closure#1}")
    predicate = location(body)
    p = PathCheck(body)
    p.call(f"@test = no_retag copy ((*_1).0: &{mark}); @arg = no_retag copy (*_2); "
           f"@args = (copy @arg,); _0 = <{mark} as Fn<(&str,)>>::call(copy @test, move @args)")
    p.read("return;")
    p = PathCheck(function(mir, SCAN))
    p.call("@iter = core::slice::<impl [&str]>::iter(copy _1)")
    p.call(f"@borrow = &mut @iter; @test = &@marker; @pred = {predicate} {{ marker: move @test }}; "
           f"@active = <std::slice::Iter<'_, &str> as Iterator>::any::<{predicate}>(move @borrow, move @pred)")
    p.call("@options = Options::<'_, '_>::new(copy _1, copy _2)")
    p.branch("switchInt(copy @active)", "0", "args.any marker")
    p.go("@end = PtrMetadata(copy _1); (@options.1: usize) = move @end")
    p.emit("let cursor := args.length")
    pred, flat = (location(function(mir, SCAN + "::{closure#" + i + "}")) for i in ("2", "3"))
    p.call(f"@source = move @options; @filter = <Options<'_, '_> as Iterator>::filter::<{pred}>"
           f"(move @source, const ZeroSized: {pred})")
    p.call(f"_0 = <Filter<Options<'_, '_>, {pred}> as Iterator>::flat_map::<std::iter::Chain<std::iter::Once<&str>, "
           f"Copied<std::slice::Iter<'_, &str>>>, {flat}>(move @filter, const ZeroSized: {flat})")
    p.read("return;")
    return p.lines + options(mir, checked)


def prescan(mir):
    p = PathCheck(function(mir, "prescan"))
    p.call("@root = Option::<&str>::None; "
           "@words = <impl IntoIterator<Item = &'a str> as IntoIterator>::into_iter(copy _1)")
    p.emit("let root : Option String := none")
    p.call("@iter = &mut @words; @item = <<impl IntoIterator<Item = &'a str> as IntoIterator>::IntoIter "
           "as Iterator>::next(move @iter)")
    p.branch("@disc = discriminant(@item); switchInt(move @disc)", "0",
             cases="1: BB, 0: BB, otherwise: BB")
    # Neither callback can be invoked on None.
    p.call("@last = copy @root; @nonempty = Option::<&str>::filter::<~>(move @last, const ZeroSized: ~)")
    p.call("_0 = Option::<&str>::map::<PathBuf, fn(&str) -> PathBuf {<PathBuf as From<&str>>::from}>"
           "(move @nonempty, <PathBuf as From<&str>>::from)")
    p.call("drop(@words)")
    p.read("return;")
    p.emit("return root")
    return p.lines


def generate(mirs, checked):
    driver = mirs["driver-options"]
    mark, definition = marker(driver)
    steps = inactive(driver, checked, mark) + prescan(mirs["chroot"])
    return ("import Std\nnamespace DriverCommandInit.Chroot\n" + definition +
            "\ndef prescan (args : List String) : Option (Option String) := do\n" +
            "\n".join(steps) + "\nend DriverCommandInit.Chroot\n")


def controls(mirs, checked):
    cases = [
        ("driver-options", SCAN + "::{closure#0}", 'const "--chroot="', 'const "-z"'),
        ("driver-options", SCAN, "[0: bb4, otherwise: bb5]", "[0: bb5, otherwise: bb4]"),
        ("driver-options", SCAN, "PtrMetadata(copy _1)", "const 0_usize"),
        ("driver-options", SCAN, "(_9.1: usize)", "(_9.2: usize)"),
        ("chroot", "prescan", "1: bb3, 0: bb17", "1: bb17, 0: bb3"),
        ("chroot", "prescan", "_21 = copy _2;", "_21 = copy _4;"),
    ]
    for package, name, old, new in cases:
        text = mirs[package]
        body = function(text, name)
        check(body.count(old) == 1, "stale chroot mutation " + old)
        bad = text.replace(body, body.replace(old, new))
        try:
            generate({**mirs, package: bad}, checked)
        except ValueError:
            continue
        raise ValueError("accepted chroot mutation " + old)
    return len(cases)
