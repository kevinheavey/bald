"""Emit a Lean membership contract from the committed option vocabulary.

Only long rows contribute. Each proof compares the independently grouped
names with the actual comparisons in a translated Rust function. The last
proof checks that every word can be looked up at its own UTF-8 byte length.
"""

import re
import sys
from collections import defaultdict
from pathlib import Path


def catalogue(path: Path) -> dict[int, list[str]]:
    rows = defaultdict(list)
    for line in path.read_text().splitlines():
        if line.startswith("#"):
            continue
        kind, word = line.split(" ")
        if kind not in {"long", "single"} or not re.fullmatch(r"[A-Za-z0-9_-]+", word):
            raise ValueError(line)
        if kind == "long":
            rows[len(word.encode())].append(word)
    if not rows:
        raise ValueError("empty long option vocabulary")
    return dict(sorted(rows.items()))


def emit(rows: dict[int, list[str]]) -> None:
    print("""import CliWords
import CliReservedRefines
open Aeneas Aeneas.Std Result bald_args_spelling CliChoice.Extracted

namespace CliLong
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
    parsed_long_option.len_{n} s = ok (decide (s ∈ entries {n})) := by
  rw [← lookup]
  simp only [parsed_long_option.len_{n}, core.str.traits.PartialEqStr.eq,
    bind_ok, decide_eq_true_eq, entries, listed, distribute]""")
    print("""
theorem classify (s : Str) :
    parsed_long_option s = ok (decide (s ∈ entries (Slice.val s).length)) := by
  simp [parsed_long_option, core.str.Str.len, Slice.len]
  split""")
    for n in rows:
        print(f"  · rename_i eq; rw [eq]; exact test_{n} s")
    print("""  · have empty : entries (Slice.val s).length = [] := by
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
    parsed_long_option s = ok true ↔ ∃ i, s ∈ entries i := by
  rw [classify]
  simp only [Result.ok.injEq, decide_eq_true_eq]
  constructor
  · exact fun h => ⟨_, h⟩
  · rintro ⟨i, present⟩
    rwa [rightLength i s present]

end CliLong""")


if __name__ == "__main__":
    emit(catalogue(Path(sys.argv[1])))
