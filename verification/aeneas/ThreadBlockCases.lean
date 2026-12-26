import ElfReplaceTls

/-! One byte of data, 4 zero-filled bytes aligned to 4, and 2 bytes of data aligned to 2. -/
open Aeneas Aeneas.Std Result bald_elf_replace_tls
namespace ThreadBlockCases

/-- Where they go in the thread-local block. -/
def offsets : Option (List Nat) :=
  match (Rebuilt.lay_out (.from [(false,1#u64,1#u64),(true,4#u64,4#u64),(false,2#u64,2#u64)] (by simp; scalar_tac))).match with
  | .ok (offsets,_) => some (offsets.val.map (·.val))
  | _ => none

def ThreadAlign := offsets
def ThreadZeroed := offsets

end ThreadBlockCases
