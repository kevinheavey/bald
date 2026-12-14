"""Lift the retained Linux stamp writer and equality gate from rustc MIR.

Match every normal block of these five small functions. Array iteration,
filesystem operations, ByteOrder::put_at and the Option/Result adapters
have their usual library contracts. Reject changes to the loop, stride,
borrows, failure paths or access to the stamp.
"""

import argparse
import re
import subprocess
import tempfile
from pathlib import Path

from relr_encode_mir import ROOT, check, functions

DEST = Path(__file__).with_name("LinkCacheWireMir.lean")

# Only the selected MetadataIdentity projections, byte order and
# comparison vary. Block numbers and operands matter throughout.
SHAPE = """
fn stamp(_1: &Path) -> Option<[u8; 40]>
bb0
  _6 = std::fs::metadata::<&Path>(copy _1) -> [return: bb1, unwind continue]
bb1
  _5 = Result::<Metadata, std::io::Error>::ok(move _6) -> [return: bb2, unwind continue]
bb2
  _4 = Option::<Metadata>::filter::<for<'a> fn(&'a Metadata) -> bool {Metadata::is_file}>(move _5, Metadata::is_file) -> [return: bb3, unwind continue]
bb3
  _3 = <Option<Metadata> as Try>::branch(move _4) -> [return: bb4, unwind continue]
bb4
  _7 = discriminant(_3)
  switchInt(move _7) -> [0: bb6, 1: bb7, otherwise: bb5]
bb5
  unreachable
bb6
  _8 = move ((_3 as Continue).0: std::fs::Metadata)
  _2 = move _8
  _10 = &_2
  _9 = metadata_stamp(copy _10) -> [return: bb8, unwind continue]
bb7
  _0 = <Option<[u8; 40]> as FromResidual<Option<!>>>::from_residual(const Option::<!>::None) -> [return: bb9, unwind continue]
bb8
  _0 = Option::<[u8; 40]>::Some(move _9)
  goto -> bb9
bb9
  return
fn metadata_stamp(_1: &Metadata) -> [u8; 40]
bb0
  _2 = metadata_identity(copy _1) -> [return: bb1, unwind continue]
bb1
  _3 = [const 0_u8; 40]
  _8 = copy (_2.FIELD: u64)
  _9 = copy (_2.FIELD: u64)
  _10 = copy (_2.FIELD: u64)
  _11 = copy (_2.FIELD: u64)
  _12 = change_time_ns(copy _1) -> [return: bb2, unwind continue]
bb2
  _7 = [move _8, move _9, move _10, move _11, move _12]
  _6 = <[u64; 5] as IntoIterator>::into_iter(move _7) -> [return: bb3, unwind continue]
bb3
  _5 = <std::array::IntoIter<u64, 5> as Iterator>::enumerate(move _6) -> [return: bb4, unwind continue]
bb4
  _4 = <Enumerate<std::array::IntoIter<u64, 5>> as IntoIterator>::into_iter(move _5) -> [return: bb5, unwind continue]
bb5
  _13 = move _4
  goto -> bb6
bb6
  _15 = &mut _13
  _14 = <Enumerate<std::array::IntoIter<u64, 5>> as Iterator>::next(copy _15) -> [return: bb7, unwind: bb13]
bb7
  _16 = discriminant(_14)
  switchInt(move _16) -> [0: bb10, 1: bb9, otherwise: bb8]
bb8
  unreachable
bb9
  _17 = copy (((_14 as Some).0: (usize, u64)).0: usize)
  _18 = copy (((_14 as Some).0: (usize, u64)).1: u64)
  _21 = &mut _3
  _20 = copy _21 as &mut [u8] (PointerCoercion(Unsize, Implicit))
  _23 = MulWithOverflow(copy _17, const 8_usize)
  assert(!move (_23.1: bool), "attempt to compute `{} * {}`, which would overflow", copy _17, const 8_usize) -> [success: bb11, unwind: bb13]
bb10
  drop(_13) -> [return: bb12, unwind continue]
bb11
  _22 = move (_23.0: usize)
  _19 = <Order<BIG> as ByteOrder>::put_at::<u64>(move _20, move _22, copy _18) -> [return: bb15, unwind: bb13]
bb12
  _0 = copy _3
  return
bb15
  goto -> bb6
fn intact(_1: &Path) -> bool
bb0
  _2 = stamp(copy _1) -> [return: bb1, unwind continue]
bb1
  _3 = Closure { kept: copy _1 }
  _0 = Option::<[u8; 40]>::is_some_and::<Closure>(move _2, move _3) -> [return: bb2, unwind continue]
bb2
  return
fn intact::{closure#0}(_1: Closure, _2: [u8; 40]) -> bool
bb0
  _9 = no_retag copy (_1.0: &std::path::Path)
  _6 = stamp_path(copy _9) -> [return: bb1, unwind continue]
bb1
  _5 = &_6
  _4 = <PathBuf as Deref>::deref(copy _5) -> [return: bb2, unwind: bb6]
bb2
  _3 = read_regular(copy _4) -> [return: bb3, unwind: bb6]
bb3
  _8 = &_2
  _7 = Closure { now: move _8 }
  _0 = Result::<Vec<u8>, std::io::Error>::is_ok_and::<Closure>(move _3, move _7) -> [return: bb4, unwind: bb6]
bb4
  drop(_6) -> [return: bb5, unwind continue]
bb5
  return
fn intact::{closure#0}::{closure#0}(_1: Closure, _2: Vec<u8>) -> bool
bb0
  _3 = &_2
  _4 = no_retag copy (_1.0: &[u8; 40])
  _0 = <Vec<u8> as PartialEq<[u8; 40]>>::CMP(move _3, copy _4) -> [return: bb1, unwind: bb3]
bb1
  drop(_2) -> [return: bb2, unwind continue]
bb2
  return
""".strip()


def emit(mir):
    fields = re.search(r"pub struct MetadataIdentity \{([^}]+)\}", (ROOT / "crates/bald-input-name/src/lib.rs").read_text())
    names = ["size", "mtime_ns", "inode", "device"]
    check(fields and fields[1].split() == " ".join(f"pub {name}: u64," for name in names).split(),
          "unexpected MetadataIdentity layout")
    lines = []
    for header, body in functions(mir).items():
        if header.startswith(("fn stamp(", "fn metadata_stamp(", "fn intact(", "fn intact::")):
            lines.append(header)
            for block, ops in body.items():
                lines.append(f"bb{block}")
                lines.extend("  " + op for op in ops)
    shape = "\n".join(lines)
    order = re.findall(r"copy \(_2\.([0-3]): u64\)", shape)
    big = re.findall(r"Order<(true|false)>", shape)
    cmp = re.findall(r">>::(eq|ne)\(", shape)
    check(len(order) == 4 and len(big) == len(cmp) == 1, "unsupported stamp expressions")
    shape = re.sub(r"copy \(_2\.[0-3]: u64\)", "copy (_2.FIELD: u64)", shape)
    shape = shape.replace(f"Order<{big[0]}>", "Order<BIG>").replace(f">>::{cmp[0]}(", ">>::CMP(")
    check(shape == SHAPE, "unsupported retained stamp MIR")
    # Five enumerated u64 stores at i*8 cover the initialized 40-byte
    # buffer exactly. Each call writes the next eight bytes in order.
    words = ", ".join("m." + names[int(i)] for i in order)
    equal = "==" if cmp == ["eq"] else "!="
    return f"""-- Generated by link_cache_wire_mir.py from bald-output-retain.
import RelrCodec

namespace LinkCacheWire

structure Metadata where
  size : Fin (256 ^ 8)
  mtime_ns : Fin (256 ^ 8)
  inode : Fin (256 ^ 8)
  device : Fin (256 ^ 8)
  ctime_ns : Fin (256 ^ 8)
  deriving DecidableEq

def stamp (m : Metadata) : List Nat :=
  Relr.serialize 8 {big[0]} [{words}, m.ctime_ns]

-- None denotes failed metadata lookup or failure to read the side file.
def intact (stat : Option Metadata) (regular : Bool) (saved : Option (List Nat)) : Bool :=
  (stat.filter (fun _ => regular)).any fun m =>
    saved.any fun bytes => bytes {equal} stamp m

end LinkCacheWire
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--write", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="stamp-mir-") as tmp:
        path = Path(tmp) / "stamp.mir"
        subprocess.run(["cargo", "rustc", "--locked", "--lib", "-p", "bald-output-retain", "--",
                        f"--emit=mir={path}"], cwd=ROOT, check=True)
        mir = path.read_text()
    program = emit(mir)
    if args.write:
        DEST.write_text(program)
        return
    check(DEST.read_text() == program, "retained stamp changed, regenerate with --write and re-prove")
    for before, after, supported in [
        ("_8 = copy (_2.0: u64)", "_8 = copy (_2.1: u64)", True),
        ("Order<false>", "Order<true>", True),
        (">>::eq(move _3, copy _4)", ">>::ne(move _3, copy _4)", True),
        ("MulWithOverflow(copy _17, const 8_usize)", "MulWithOverflow(copy _17, const 4_usize)", False),
        ("switchInt(move _16) -> [0: bb10, 1: bb9", "switchInt(move _16) -> [0: bb9, 1: bb10", False),
    ]:
        try:
            changed = emit(mir.replace(before, after))
        except ValueError:
            check(not supported, f"unexpected rejection of {after}")
        else:
            check(supported and changed != program, f"missed stamp mutation: {after}")
    print("Matched retained stamp MIR, checked five mutations")


if __name__ == "__main__":
    main()
