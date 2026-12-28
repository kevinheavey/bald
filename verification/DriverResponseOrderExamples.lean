import DriverResponseOrder

namespace DriverResponseOrder
open CoreLink LinkReference

-- Any lookup beyond the one response file would be an unrecorded lookup.
private def disk (bytes : ByteArray) : Files where
  known name := name == "objects.rsp"
  read name := if name == "objects.rsp" then some bytes else none

private def objects := ["z dir/z.o", "a\"b.o", "c\\d.o", "z dir/z.o"]
private def quoted := "\"z dir/z.o\"\n\"a\\\"b.o\"\n\"c\\\\d.o\"\n\"z dir/z.o\"\n".toUTF8

theorem repeated :
    ((Invocation.driver "ld.bfd").expand ["@objects.rsp"] : Snapshot _).run (disk quoted) =
      .ok objects := by
  apply ordered
  · rfl
  · rfl
  · decide +kernel
  · simp [objects]
    all_goals decide +kernel

local instance : DecidableEq (Result (List String))
  | .ok a, .ok b => decidable_of_iff (a = b) (by simp)
  | .error a, .error b => decidable_of_iff (a = b) (by simp)
  | .ok _, .error _ | .error _, .ok _ => isFalse (by simp)

-- Swapping two occurrences preserves the multiset but changes argv.
theorem swapped :
    ((Invocation.driver "ld.bfd").expand ["@objects.rsp"] : Snapshot _).run (disk quoted) ≠
      .ok ["z dir/z.o", "c\\d.o", "a\"b.o", "z dir/z.o"] := by
  rw [repeated]
  decide +kernel

-- With single quotes GNU retains the backslash. LLVM would drop it.
theorem singleQuoted :
    ((Invocation.driver "ld.bfd").expand ["@objects.rsp"] : Snapshot _).run
      (disk "'z z.o' 'a\\b.o' 'c c.o'".toUTF8) = .ok ["z z.o", "a\\b.o", "c c.o"] := by
  decide +kernel

-- An invalid byte after a complete quoted path rejects the entire file.
theorem invalidUtf8 :
    ((Invocation.driver "ld.bfd").expand ["@objects.rsp"] : Snapshot _).run
      (disk ("\"a b.o\"\n".toUTF8.push 0xff)) = .error "objects.rsp is not UTF-8 text" := by
  decide +kernel

#print axioms selected
#print axioms ordered
#print axioms repeated
#print axioms swapped
#print axioms singleQuoted
#print axioms invalidUtf8

end DriverResponseOrder
