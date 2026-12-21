"""Emit a Lean membership contract from the committed option vocabulary.

The independently grouped names are checked against the comparisons in
the translated Rust functions. The packed mode specifies the native and
GNU PE names directly, without byte offsets or packed tables.
"""

import argparse
import re
from collections import defaultdict
from pathlib import Path


def catalogue(path: Path, kind: str) -> dict[int, list[str]]:
    rows = defaultdict(list)
    for line in path.read_text().splitlines():
        if line.startswith("#"):
            continue
        if kind in {"parsed", "single"}:
            tag, word = line.split(" ")
            if tag not in {"long", "single"}:
                raise ValueError(line)
            if (tag == "single") != (kind == "single"):
                continue
        else:
            word, identity = line.split(" ", 1)
            mode = identity.split(":", 1)[0].split("@", 1)[1]
            if mode not in {"required_argument", "optional_argument", "no_argument"}:
                raise ValueError(line)
            if kind == "required" and mode != "required_argument":
                continue
        if not re.fullmatch(r"[A-Za-z0-9_-]+", word):
            raise ValueError(line)
        rows[len(word.encode())].append(word)
    if not rows:
        raise ValueError("empty long option vocabulary")
    return {size: sorted(rows[size]) for size in sorted(rows)}


def emit(rows: dict[int, list[str]], namespace: str, function: str) -> None:
    print(f"""
namespace {namespace}
attribute [local implicit_reducible] Str
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def entries : Nat → List Str""")
    for size, words in rows.items():
        values = ", ".join(f'toStr "{w}"' for w in words)
        print(f"  | {size} => [{values}]")
    print("  | _ => []")
    for n in rows:
        print(f"""
private theorem test_{n} (s : Str) :
    {function}.len_{n} s = ok (decide (s ∈ entries {n})) := by
  rw [← lookup]
  simp only [{function}.len_{n}, core.str.traits.PartialEqStr.eq,
    bind_ok, decide_eq_true_eq, entries, listed, distribute]""")
    print(f"""
theorem classify (s : Str) :
    {function} s = ok (decide (s ∈ entries (Slice.val s).length)) := by
  simp [{function}, core.str.Str.len, Slice.len]
  split""")
    for n in rows:
        print(f"  · rename_i eq; rw [eq]; exact test_{n} s")
    print(f"""  · have empty : entries (Slice.val s).length = [] := by
      unfold entries
      split <;> first | contradiction | rfl
    simp [empty]

private theorem literal (s : String) (bound) :
    (Slice.val (toStr s bound)).length = s.utf8ByteSize := by
  simp [toStr, ByteArray.length_toList]

theorem rightLength (i : Nat) (s : Str) (known : s ∈ entries i) :
    (Slice.val s).length = i := by
  unfold entries at known
  split at known <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at known
  all_goals repeat' first | subst s; rw [literal]; rfl | cases ‹_ ∨ _›

theorem recognized (s : Str) :
    {function} s = ok true ↔ ∃ i, s ∈ entries i := by
  rw [classify]
  simp only [Result.ok.injEq, decide_eq_true_eq]
  constructor
  · exact fun h => ⟨_, h⟩
  · rintro ⟨i, present⟩
    rwa [rightLength i s present]

end {namespace}""")


def identities(path: Path) -> None:
    """Number distinct signatures in declaration order and keep the pass bit."""
    entries = []
    seen = set()
    for line in path.read_text().splitlines():
        if line.startswith("#"):
            continue
        word, identity = line.split(" ", 1)
        if not re.fullmatch(r"[A-Za-z0-9_-]+", word) or word in seen:
            raise ValueError(line)
        if not re.fullmatch(r"(regular|two)@(required_argument|optional_argument|no_argument):.+", identity):
            raise ValueError(line)
        entries.append((word, identity))
        seen.add(word)
    signatures = list(dict.fromkeys(identity for _, identity in entries))
    if not signatures:
        raise ValueError("empty GNU vocabulary")
    print("import CliText")
    print("open Aeneas Aeneas.Std")
    print("namespace CliAbbrev")
    print("def declared : List (Str × Std.U16) := [")
    rows = []
    for word, identity in entries:
        number = 2 * signatures.index(identity) + int(identity.startswith("two@"))
        rows.append(f'  (toStr "{word}", {number}#u16)')
    print(",\n".join(rows))
    print("]")
    print("end CliAbbrev")


def packed(directory: Path) -> None:
    """Specify the flags on each name independently of the Rust packing."""
    print("import CliText")
    print("open Aeneas Aeneas.Std CliText")
    print("namespace CliSorted.Declared")
    for kind, file in [("native", "native.txt"), ("pe", "gnu-pe.txt")]:
        entries: dict[str, bool] = {}
        for line in (directory / file).read_text().splitlines():
            if line.startswith("#"):
                continue
            count, word = line.split(" ")
            if kind == "native":
                if count != "1" or not word.startswith("-"):
                    raise ValueError(line)
                name = word.removeprefix("-").removeprefix("-")
                entries[name] = entries.get(name, False) or word == f"-{name}"
            else:
                if count not in {"0", "1"} or word in entries:
                    raise ValueError(line)
                entries[word] = count == "1"
            if not re.fullmatch(r"[A-Za-z0-9_-]+", word):
                raise ValueError(line)
        if not entries:
            raise ValueError(f"empty vocabulary in {file}")
        print(f"def {kind} : List (List Std.U8 × Bool) := [")
        print(",\n".join(f'  (bytes (toStr "{w}"), {str(entries[w]).lower()})' for w in sorted(entries)))
        print("]")
    print("end CliSorted.Declared")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("path", type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--identities", action="store_true")
    mode.add_argument("--gnu", action="store_true")
    mode.add_argument("--single", action="store_true")
    mode.add_argument("--packed", action="store_true")
    args = parser.parse_args()
    if args.identities:
        identities(args.path)
        raise SystemExit
    if args.packed:
        packed(args.path)
        raise SystemExit
    header = "CliPrefix.Funs" if args.single else "CliGnu.Funs" if args.gnu else "CliWords"
    print(f"import {header}")
    print("import CliReservedRefines")
    print("open Aeneas Aeneas.Std Result CliChoice.Extracted")
    if args.single:
        emit(catalogue(args.path, "single"), "CliPrefix.Single", "parsed_single_option")
    elif args.gnu:
        emit(catalogue(args.path, "gnu"), "CliGnu.Names", "CliPrefix.exact_gnu_long_option")
        emit(catalogue(args.path, "required"), "CliGnu.Required", "CliPrefix.gnu_required_option")
    else:
        print("open bald_args_spelling")
        emit(catalogue(args.path, "parsed"), "CliLong", "parsed_long_option")
